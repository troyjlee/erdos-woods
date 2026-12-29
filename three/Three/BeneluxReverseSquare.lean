import Three.BeneluxReverseCost

/-!
# Two reverse squares preclude a forward square on the remaining column

The gains at the reverse columns have distinct primes, so the square
of their gcd product costs at least 6x(x+1). A forward square at the
remaining column pays for the full larger entry. Their product cannot
fit into twice the gap. No finite enumeration is used here.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

private theorem four {a b : ℕ} (ha : a ∣ 4) (hb : 2 < b)
    (same : a.primeFactors = b.primeFactors) : 4 ∣ b := by
  have eq : b = 2^b.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp dv
    have pa := Nat.dvd_of_mem_primeFactors (same.symm.subset
      (Nat.mem_primeFactors.mpr ⟨hp,dv,by omega⟩))
    have p2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from pa.trans ha)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp p2
  have high : 2 ≤ b.primeFactorsList.length := by
    by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b.primeFactorsList.length ≤ 1 by omega)
    omega
  exact eq.symm ▸ pow_dvd_pow 2 high

theorem start {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) : 2 < x := by
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show y ≠ 1 by omega)
  have dx := Nat.dvd_of_mem_primeFactors (s₀.symm.subset
    (Nat.mem_primeFactors.mpr ⟨hp,pd,by omega⟩))
  have lo := hp.two_le.trans (Nat.le_of_dvd hx dx)
  by_contra! small
  have eq : x = 2 := by omega
  subst x
  have h := four (by decide) (by omega) s₀
  have h' := four (by decide) (by omega) s₂
  omega

private theorem sharp {x y : ℕ} (lt : x < y) :
    x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) ≤ 2*(y-x) := by
  have pos : 0 < (if 2 ∣ y then 2 else 1 : ℕ) := by split <;> decide
  apply (Nat.le_of_dvd (Nat.mul_pos pos (Nat.sub_pos_of_lt lt)) (triple_product_dvd x y)).trans
  exact Nat.mul_le_mul_right _ (by split <;> decide)

/-- A genuine gain in the square of the gcd is mandatory at the
remaining position once the larger entry is below the square. -/
theorem square_bound {x y i G H : ℕ} (hx : 2 < x) (lt : x < y) (hi : i ≤ 2)
    (pair : 6*x*(x+1) ≤ G^2) (prod : G*H ≤ 2*(y-x)) (sq : y+i ≤ (x+i)^2) :
    H^2 < y+i := by
  by_contra! big
  have h : 6*x*(x+1)*(y+i) ≤ 4*(y-x)^2 := by
    apply (Nat.mul_le_mul pair big).trans
    simpa only [mul_pow,show 2^2 = (4:ℕ) from rfl] using Nat.pow_le_pow_left prod 2
  have hgap : (y-x)^2 ≤ (x+1)^2*(y+i) := by
    have aux := Nat.mul_le_mul_left (y+i-1) sq
    have lt' : 0 < y+i := by omega
    zify [lt.le,lt'.le,show 1 ≤ y+i by omega] at aux ⊢
    have hi' : ((x:ℤ)+i-1)^2 ≤ ((x:ℤ)+1)^2 := by
      zify at hx hi
      nlinarith
    nlinarith only [aux, mul_le_mul_of_nonneg_right hi' (show (0:ℤ) ≤ y+i by omega)]
  have pos : 0 < y+i := by omega
  have bad := Nat.le_of_mul_le_mul_right
    (h.trans (show 4*(y-x)^2 ≤ 4*(x+1)^2*(y+i) by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hgap)) pos
  nlinarith only [bad,hx]

private theorem exclude {x y i G : ℕ} (hx : 2 < x) (lt : x < y) (hi : i ≤ 2)
    (pair : 6*x*(x+1) ≤ G^2) (prod : G*(x+i).gcd (y+i) ≤ 2*(y-x))
    (cap : y+i ∣ (x+i)^2) : False := by
  have pos : 0 < x+i := by omega
  have large := weighted_gcd pos (by decide : 1 ≤ 2) (b:=y+i) (by simpa using cap)
  exact (square_bound hx lt hi pair prod (Nat.le_of_dvd (Nat.pow_pos pos) cap)).not_ge
    (by simpa using large)

/-- The two reverse squares alone, in any placement, prevent the
larger entry on the third column from dividing the smaller square. -/
theorem squares {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (s₀ : x.primeFactors = y.primeFactors)
    (s₁ : (x+1).primeFactors = (y+1).primeFactors)
    (s₂ : (x+2).primeFactors = (y+2).primeFactors) :
    (x+1 ∣ (y+1)^2 → x+2 ∣ (y+2)^2 → ¬ y ∣ x^2) ∧
    (x ∣ y^2 → x+2 ∣ (y+2)^2 → ¬ y+1 ∣ (x+1)^2) ∧
    (x ∣ y^2 → x+1 ∣ (y+1)^2 → ¬ y+2 ∣ (x+2)^2) := by
  have high := start hx lt s₀ s₂
  have prod := sharp lt
  refine ⟨?_,?_,?_⟩
  · intro a b
    have pair := square_pair (Nat.succ_pos x) (Nat.succ_lt_succ lt) (d:=1)
      (by decide) (by decide) s₁ s₂ a b
    rw [mul_assoc, mul_comm] at prod
    exact exclude high lt (i:=0) (by decide) (le_trans (by nlinarith) pair) prod
  · intro a b
    have pair := square_pair hx lt (d:=2) (by decide) (by decide) s₀ s₂ a b
    rw [mul_right_comm] at prod
    exact exclude high lt (i:=1) (by decide) (le_trans (by nlinarith) pair) prod
  · intro a b
    have pair := square_pair hx lt (d:=1) (by decide) (by decide) s₀ s₁ a b
    exact exclude high lt (i:=2) (by decide) pair prod

#print axioms squares
end ErdosWoods.Three.Benelux.Reverse
