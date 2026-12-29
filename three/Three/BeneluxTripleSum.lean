import Three.BeneluxTripleMixed
import Three.BeneluxTripleLoss
import Three.BeneluxTripleProduct

/-!
# A strict bound on three rational weights

If each large entry raised to its own weight divides a common power of
its partner, the three weights sum to less than the common exponent.
In particular the three reciprocal exponents sum to less than one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux

private theorem quarter {a b i n : ℕ} (hn : 0 < n)
    (h : b^i ∣ a^n) (miss : ¬ b ∣ a^4) : 4*i < n := by
  by_contra! big
  have pi : i ≠ 0 := by omega
  apply miss
  rw [← Nat.pow_dvd_pow_iff pi, ← pow_mul]
  exact h.trans (pow_dvd_pow a big)

private theorem three_cost {j n : ℕ} (h : 4*j < n) : 2^n ≤ 3^(n-j) := by
  have a : 2^(4*j) ≤ 3^(3*j) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (n-4*j)
  have t := Nat.mul_le_mul a b
  rwa [←pow_add, ←pow_add, show 4*j+(n-4*j)=n by omega,
    show 3*j+(n-4*j)=n-j by omega] at t

private theorem total {p q r i j k n L A B C y : ℕ}
    (sum : i+j+k=n) (hn : 0 < n) (small : p*q*r < L*y)
    (a : A*y^i ≤ p^n) (b : B*y^j ≤ q^n) (c : C*y^k ≤ r^n)
    (cost : L^n ≤ A*B*C) : False := by
  apply (Nat.pow_lt_pow_left small hn.ne').not_ge
  calc
    (L*y)^n = L^n*y^(i+j+k) := by rw [sum,mul_pow]
    _ ≤ (A*B*C)*y^(i+j+k) := Nat.mul_le_mul_right _ cost
    _ = A*y^i*(B*y^j)*(C*y^k) := by rw [pow_add,pow_add]; ring
    _ ≤ p^n*q^n*r^n := Nat.mul_le_mul (Nat.mul_le_mul a b) c
    _ = (p*q*r)^n := by rw [mul_pow,mul_pow]

private theorem boundary {x y i j k n : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (mid : (x+1).primeFactors = (y+1).primeFactors)
    (right : (x+2).primeFactors = (y+2).primeFactors)
    (hn : 0 < n) (sum : i+j+k=n)
    (a : y^i ∣ x^n) (b : (y+1)^j ∣ (x+1)^n) (c : (y+2)^k ∣ (x+2)^n) : False := by
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  have hk : k ≤ n := by omega
  have small := triple_product hx lt
  have A : 1*y^i ≤ (x.gcd y)^n := by simpa using weighted_gcd hx hi a
  have B : 1*y^j ≤ ((x+1).gcd (y+1))^n := by
    rw [one_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ y) _).trans (weighted_gcd (by omega) hj b)
  have C : 1*y^k ≤ ((x+2).gcd (y+2))^n := by
    rw [one_mul]
    exact (Nat.pow_le_pow_left (by omega : y ≤ y+2) _).trans (weighted_gcd (by omega) hk c)
  by_cases ev : 2 ∣ y
  · simp only [ev, ↓reduceIte] at small
    by_cases d : x ∣ y ∨ x+2 ∣ y+2
    · obtain ⟨L,M,R⟩ := Mixed.triple hx lt left mid right
      have j4 := quarter hn b (d.elim L R)
      have m : ¬ x+1 ∣ y+1 := by
        intro t
        have i4 := quarter hn a (M t).1
        have k4 := quarter hn c (M t).2
        omega
      have extra : 3^(n-j)*y^j ≤ ((x+1).gcd (y+1))^n := by
        apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ y) _)).trans
        apply weighted_loss (by omega) (by omega) mid m hj b
        intro p hp
        obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
        have := pr.two_le
        by_contra! h
        rw [show p = 2 by omega] at dv
        omega
      exact total sum hn small A extra C (by simpa using three_cost j4)
    · obtain ⟨l,r⟩ := not_or.mp d
      have first := weighted_loss hx lt left l hi a
        (L:=2) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      have last : 2^(n-k)*y^k ≤ ((x+2).gcd (y+2))^n := by
        apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : y ≤ y+2) _)).trans
        exact weighted_loss (by omega) (by omega) right r hk c
          (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      apply total sum hn small first B last
      rw [mul_one, ←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [ev, ↓reduceIte] at small
    exact total sum hn small A B C (by simp)

/-- No three weights with total at least n can occur in a matching triple.
The weights need not divide n, and some of them may be zero. -/
theorem weighted_sum {x y i j k n : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (mid : (x+1).primeFactors = (y+1).primeFactors)
    (right : (x+2).primeFactors = (y+2).primeFactors)
    (hn : 0 < n)
    (a : y^i ∣ x^n) (b : (y+1)^j ∣ (x+1)^n) (c : (y+2)^k ∣ (x+2)^n) :
    i+j+k < n := by
  by_contra! big
  apply boundary (i := min i n) (j := min j (n-i)) (k := n-i-j)
      hx lt left mid right hn (by omega)
  · exact (pow_dvd_pow _ (min_le_left ..)).trans a
  · exact (pow_dvd_pow _ (min_le_left ..)).trans b
  · exact (pow_dvd_pow _ (by omega : n-i-j ≤ k)).trans c

private theorem min_exp {a b e : ℕ} (lt : a < b) (pa : 0 < a)
    (cap : b ∣ a^e) : 2 ≤ e := by
  by_contra! low
  have := (Nat.le_of_dvd (Nat.pow_pos pa) cap).trans
    (Nat.pow_le_pow_right pa (by omega : e ≤ 1))
  rw [pow_one] at this
  omega

/-- In any matching triple, 1/i + 1/j + 1/k < 1 for every choice of
exponents covering the three larger entries. -/
theorem reciprocal_sum {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (left : x.primeFactors = y.primeFactors)
    (mid : (x+1).primeFactors = (y+1).primeFactors)
    (right : (x+2).primeFactors = (y+2).primeFactors)
    (a : y ∣ x^i) (b : y+1 ∣ (x+1)^j) (c : y+2 ∣ (x+2)^k) :
    i*j + i*k + j*k < i*j*k := by
  have hi := min_exp lt hx a
  have hj := min_exp (by omega) (by omega) b
  have hk := min_exp (by omega) (by omega) c
  have hn : 0 < i*j*k := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have ab := pow_dvd_pow_of_dvd a (j*k)
  have bb := pow_dvd_pow_of_dvd b (i*k)
  have cb := pow_dvd_pow_of_dvd c (i*j)
  rw [←pow_mul,←mul_assoc] at ab
  rw [←pow_mul,←mul_assoc,mul_comm j i] at bb
  rw [←pow_mul,mul_comm k (i*j)] at cb
  have := weighted_sum hx lt left mid right hn ab bb cb
  omega

#print axioms weighted_sum
#print axioms reciprocal_sum
end ErdosWoods.Three.Benelux
