module

public import Grid.Comparison.Windows
public import Mathlib.NumberTheory.LucasPrimality

/-!
# Certificates for a fixed four-term block

A certificate lists distinct primes dividing the product of the four consecutive
entries. The product of these primes is a lower bound for the radical. An integer
power comparison then gives a strict lower bound without rounding real logarithms.
The lemmas below apply to individually certified starts. They make no assertion
that a particular finite list covers all possible counterexamples.
-/

@[expose] public section

namespace ErdosWoods.Comparison.Four

set_option exponentiation.threshold 1001

/-- The radical of the four consecutive entries starting at `y`. -/
def blockRad (y : ℕ) : ℕ := rad (y * (y + 1) * (y + 2) * (y + 3))

/-- Exact integer form of the strict exponent `(e+1)/e` bound, for positive `e`. -/
def PassesAt (e y : ℕ) : Prop := 0 < y ∧ y ^ (e + 1) < blockRad y ^ e

/-- The published exponent 1001/1000. -/
def Passes (y : ℕ) : Prop := PassesAt 1000 y

theorem PassesAt.lt_rad {e y : ℕ} (h : PassesAt e y) : y < blockRad y := by
  exact lt_of_not_ge fun le => h.2.not_ge ((Nat.pow_le_pow_left le e).trans
    (Nat.pow_le_pow_right h.1 (Nat.le_succ e)))

/-- Increasing the denominator weakens the required exponent. -/
theorem PassesAt.mono {e n y : ℕ} (h : PassesAt e y) (hen : e ≤ n) : PassesAt n y := by
  refine ⟨h.1, ?_⟩
  induction n, hen using Nat.le_induction with
  | base => exact h.2
  | succ k _ ih =>
    rw [Nat.pow_succ y (k + 1), Nat.pow_succ (blockRad y) k]
    exact (Nat.mul_lt_mul_of_pos_right ih h.1).trans_le
      (Nat.mul_le_mul_left _ h.lt_rad.le)

/-- A list of independently established prime numbers. -/
def Primes : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ Primes ps

theorem Primes.member {ps : List ℕ} (hs : Primes ps) {p : ℕ} (h : p ∈ ps) : p.Prime := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    rw [Primes] at hs
    rcases List.mem_cons.mp h with rfl | h
    · exact hs.1
    · exact ih hs.2 h

theorem Primes.of_dvd {qs : List ℕ} (hs : Primes qs) {p : ℕ} (hp : p.Prime)
    (h : p ∣ qs.prod) : p ∈ qs := by
  induction qs with
  | nil =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h
    exact (hp.one_lt.not_ge hle).elim
  | cons q qs ih =>
    rw [Primes] at hs
    rw [List.prod_cons, hp.dvd_mul] at h
    exact List.mem_cons.mpr (h.imp (Nat.prime_dvd_prime_iff_eq hp hs.1).mp (ih hs.2))

/-- Binary modular exponentiation using a supplied bound on the bit count. -/
def powMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, e => (powMod p a n (e / 2) ^ 2 * a ^ (e % 2)) % p

theorem powMod_cast {p a n e : ℕ} (he : e < 2 ^ n) :
    (powMod p a n e : ZMod p) = (a : ZMod p) ^ e := by
  induction n generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    simp [powMod, he0]
  | succ n ih =>
    rw [pow_succ] at he
    rw [powMod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih (e := e / 2) (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega

theorem powMod_lt {p a n e : ℕ} (hp : 1 < p) : powMod p a n e < p := by
  cases n with
  | zero => exact hp
  | succ n => exact Nat.mod_lt _ (by omega)

/-- A Lucas certificate. Repetitions in the factorization of `p - 1` are allowed. -/
theorem prime_of_certificate (p a n : ℕ) (qs : List ℕ) (primes : Primes qs)
    (hp : 1 < p) (size : p ≤ 2 ^ n) (factor : qs.prod = p - 1)
    (top : powMod p a n (p - 1) = 1)
    (test : ∀ q ∈ qs, powMod p a n ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  have lt : p - 1 < 2 ^ n := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod_cast lt, top, Nat.cast_one]
  intro q hq hd eq
  have hm := primes.of_dvd hq (by rwa [factor])
  apply test q hm
  have pow := powMod_cast (p := p) (a := a) ((Nat.div_le_self (p - 1) q).trans_lt lt)
  rw [eq] at pow
  have hval := congrArg ZMod.val pow
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (powMod_lt hp),
    ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at hval

theorem passes_at_of_certificate (e y : ℕ) (ps : List ℕ) (primes : Primes ps)
    (hy : 0 < y) (nodup : ps.Nodup)
    (divides : ∀ p ∈ ps, p ∣ y * (y + 1) * (y + 2) * (y + 3))
    (enough : y ^ (e+1) < ps.prod ^ e) : PassesAt e y := by
  have hsub : ps.toFinset ⊆ (y * (y + 1) * (y + 2) * (y + 3)).primeFactors := by
    intro p hp
    have hm := List.mem_toFinset.mp hp
    exact Nat.mem_primeFactors.mpr ⟨primes.member hm, divides p hm, by positivity⟩
  have hle : ps.prod ≤ blockRad y := by
    apply Nat.le_of_dvd (pos_rad _)
    have h := Finset.prod_dvd_prod_of_subset _ _ id hsub
    rw [List.prod_toFinset id nodup, List.map_id] at h
    exact h
  exact ⟨hy, enough.trans_le (Nat.pow_le_pow_left hle _)⟩

theorem passes_of_certificate (y : ℕ) (ps : List ℕ) (primes : Primes ps)
    (hy : 0 < y) (nodup : ps.Nodup)
    (divides : ∀ p ∈ ps, p ∣ y * (y + 1) * (y + 2) * (y + 3))
    (enough : y ^ 1001 < ps.prod ^ 1000) : Passes y :=
  passes_at_of_certificate 1000 y ps primes hy nodup divides enough

theorem Passes.no_small_support {y d : ℕ} (h : Passes y) (hd : 0 < d) (hlt : d < y) :
    ¬ Supported 4 y d := by
  intro hs
  have dvd : blockRad y ∣ d := by
    have := (supported_iff_rad_dvd h.1).mp hs
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.add_zero,
      one_mul, blockRad] using this
  have le : blockRad y ≤ y := (Nat.le_of_dvd hd dvd).trans hlt.le
  exact h.2.not_ge ((Nat.pow_le_pow_left le 1000).trans
    (Nat.pow_le_pow_right h.1 (by decide)))

/-- A single certified upper start excludes every smaller positive start,
even if matching is replaced by containment in this direction. -/
theorem Passes.distinguishes {x y : ℕ} (h : Passes y) (hx : 0 < x) (hlt : x < y) :
    ∃ i < 4, ∃ p ∈ (y + i).primeFactors, p ∉ (x + i).primeFactors := by
  by_contra! hall
  apply h.no_small_support (d := y - x) (by omega) (by omega)
  intro i hi p hp hpy
  have hmx := hall i hi p (Nat.mem_primeFactors.mpr ⟨hp, hpy, by omega⟩)
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hpy (Nat.dvd_of_mem_primeFactors hmx)

end ErdosWoods.Comparison.Four
