// Necessary-condition filter for a violation of the odd-radical inequality.
// Usage: ./filter B > candidates.txt. See README.md for the proof and format.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

using N = std::uint64_t;
constexpr N max_natural = std::numeric_limits<N>::max();
constexpr N support_stop = N{1} << 21; // 2*support_stop^3 = 2^64
constexpr N trial_stop = N{1} << 22;   // trial_stop^3 > 2^64
static_assert(std::numeric_limits<unsigned>::digits == 32);

struct Trial {
    N p, inverse, quotient, square;
    explicit Trial(N prime) : p(prime), inverse(1),
        quotient(max_natural / prime), square(prime * prime) {
        // Six Newton iterations double one correct low bit to 64.
        // The unsigned multiplications and subtraction wrap intentionally.
        if (prime == trial_stop) return; // sentinel
        for (unsigned j = 0; j < 6; ++j) inverse *= 2 - prime * inverse;
        if (prime * inverse != 1) throw std::logic_error("bad inverse");
    }
};

struct PowerTest {
    unsigned exponent;
    unsigned modulus;
    std::vector<bool> possible;
    PowerTest(unsigned e, unsigned mod) : exponent(e), modulus(mod), possible(mod) {
        for (N a = 0; a < mod; ++a) {
            N r = 1;
            for (unsigned i = 0; i < e; ++i) r = r * a % mod;
            possible[r] = true;
        }
    }
};

// Compare base^exponent with x. No overflowing intermediate products.
static int compare_power(N base, unsigned exponent, N x) {
    N cutoff = x / base, y = 1;
    for (unsigned j = 0; j < exponent; ++j) {
        if (y > cutoff) return 1;
        y *= base;
    }
    return (y > x) - (y < x);
}

class Search {
    N bound;
    N max_n; // Exactly B+1, even at the largest permitted B.
    std::vector<unsigned> divisor;
    std::vector<Trial> trials;
    std::vector<PowerTest> powers;
    std::array<bool, 256> squares{};
    std::array<unsigned, 21> factors{};
    unsigned count = 0;
    N visited = 0;
    N kept = 0;

    void tables() {
        // For each odd number >1 below trial_stop, store a prime factor.
        divisor.resize(trial_stop);
        for (N p = 3; p < trial_stop; p += 2) {
            if (divisor[p] != 0) continue;
            trials.emplace_back(p);
            for (N j = p; j < trial_stop; j += 2 * p) divisor[j] = unsigned(p);
        }
        trials.emplace_back(trial_stop);
        for (unsigned j = 0; j < squares.size(); ++j) squares[j * j % 256] = true;
        for (unsigned e = 3; e < 64; e += 2) {
            if (divisor[e] != e) continue;
            // A filter for e-th powers. Any modulus would be sound.
            auto it = std::find_if(trials.begin(), trials.end(),
                [e](const Trial& t) { return (t.p - 1) % e == 0; });
            if (it == trials.end()) throw std::logic_error("missing modulus");
            powers.emplace_back(e, unsigned(it->p));
        }
    }

    // Here x > 1 and every prime factor of x is at least p.
    bool possible_power(N x, N p) const {
        unsigned bits = unsigned(std::bit_width(x));
        if (squares[x % 256]) {
            // Exclusive upper endpoint at most 2^32, so mid*mid fits.
            N lo = p, hi = N{1} << ((bits + 1) / 2);
            while (lo < hi) {
                N mid = (lo + hi) / 2;
                N v = mid * mid;
                if (v == x) return true;
                if (v > x) hi = mid;
                else lo = mid + 1;
            }
        }
        // Any nonsquare prime power of exponent >1 is an e-th power
        // for at least one odd prime e < 64.
        unsigned floor_logp = unsigned(std::bit_width(p)) - 1;
        for (const auto& test : powers) {
            unsigned e = test.exponent;
            if (floor_logp * e >= bits) break;
            if (!test.possible[x % test.modulus]) continue;
            N lo = p, hi = N{1} << ((bits + e - 1) / e);
            while (lo < hi) {
                N mid = (lo + hi) / 2;
                int cmp = compare_power(mid, e, x);
                if (cmp == 0) return true;
                if (cmp > 0) hi = mid;
                else lo = mid + 1;
            }
        }
        return false;
    }

    // May return false positives, never rejects when R(m) <= budget.
    bool possible_radical(N m, N budget) const {
        m >>= std::countr_zero(m); // m is positive
        const auto* t = trials.data();
        while (t->square <= std::min(m, budget) && t->p < trial_stop) {
            // For odd p, the product modulo 2^64 is at most floor(MAX/p)
            // exactly when p divides m, and is then precisely m/p.
            if (m * t->inverse <= t->quotient) {
                do { m *= t->inverse; } while (m * t->inverse <= t->quotient);
                budget /= t->p;
            }
            ++t;
        }
        if (m <= budget) return true;
        if (t->square > m) return false; // residual 1 or prime
        return m > 1 && possible_power(m, t->p);
    }

    void check(N n, N r, unsigned i) {
        N b = n - i;
        if (b > bound) return;
        N m = i == 0 ? b + 1 : b;
        N budget = (b - 1) / (2 * r * (r + 2));
        if (possible_radical(m, budget)) {
            if (kept == max_natural) throw std::overflow_error("candidate count");
            ++kept;
            std::cout << r << ' ' << n << ' ' << i << '\n';
        }
    }

    // n starts at r, then receives arbitrary extra copies of its odd
    // primes. Powers of 2 are inserted last. Retain 2*r^3 < n <= max_n.
    void generate(N r, N min_n, N n, unsigned index) {
        if (index == count) {
            if (n < min_n) {
                unsigned shift = unsigned(std::bit_width((min_n - 1) / n));
                if (shift >= 64 || n > (max_n >> shift)) return;
                n <<= shift;
            }
            for (;;) {
                ++visited; // each n occurs once
                check(n, r, 0);
                check(n, r, 1);
                if (n > max_n / 2) return;
                n *= 2;
            }
        }
        N p = factors[index], cutoff = max_n / p;
        for (;;) {
            generate(r, min_n, n, index + 1);
            if (n > cutoff) return;
            n *= p;
        }
    }

public:
    explicit Search(N B) : bound(B), max_n(B + 1) { tables(); }

    void run() {
        std::cout << "BENELUX 1 " << bound << '\n';
        for (N r = 1; r < support_stop; r += 2) {
            N min_n = 2 * r * r * r + 1;
            if (min_n > max_n) break;
            N tmp = r;
            count = 0;
            while (tmp > 1) {
                unsigned p = divisor[tmp];
                tmp /= p;
                if (tmp % p == 0) break; // not squarefree
                factors[count++] = p;
            }
            if (tmp == 1) generate(r, min_n, r, 0);
        }
        std::cout << "END " << bound << ' ' << visited << ' ' << kept << std::endl;
        if (!std::cout) throw std::runtime_error("output failed");
        std::cerr << "bound=" << bound << " visited=" << visited << " retained=" << kept << '\n';
    }
};

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: filter B\n";
        return 2;
    }
    std::string_view s(argv[1]);
    N limit = 0;
    auto [ptr, ec] = std::from_chars(s.begin(), s.end(), limit);
    if (ec != std::errc() || ptr != s.end() || limit == 0 || limit == max_natural) {
        std::cerr << "Require 1 <= B <= 18446744073709551614\n";
        return 2;
    }
    Search(limit).run();
}
