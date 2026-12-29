import Three.BeneluxAllowance

/-!
# The first size bound implies the height test pointwise

One factor of each first value pays for the smaller coefficient
when the larger endpoint is twice an odd number. The second
factor can be traded against the height allowance.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

private theorem outer {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (same : x.primeFactors = y.primeFactors) :
    (if 2 ∣ y then 6 else 17) ≤ coefficient y * unused x y := by
  have p : 0 < unused x y := unused_pos hx
  unfold coefficient
  by_cases two : 2 ∣ y
  · rw [ite_eq_left two, ite_eq_left two]
    by_cases four : 4 ∣ y
    · rw [ite_eq_left four]; omega
    rw [ite_eq_right four]
    suffices unused x y ≠ 1 by omega
    intro t
    obtain ⟨_,d⟩ := unused_one hx same t
    have even : 2 ∣ x := Nat.dvd_of_mem_primeFactors (same.symm.subset
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hy.ne'⟩))
    exact four ((pow_dvd_pow_of_dvd even 2).trans d)
  rw [ite_eq_right two,ite_eq_right two]
  omega

private theorem inner {X Y : ℕ} (hx : 1 < X) (same : X.primeFactors = Y.primeFactors) :
    2 ≤ unused X Y * allowance X Y ∧
    (¬ 2 ∣ X → 3 ≤ unused X Y * allowance X Y) := by
  have p : 0 < unused X Y := unused_pos (by omega)
  by_cases one : unused X Y = 1
  · have d := (unused_one (by omega) same one).2
    have e : low (X^2) Y = 1 := by
      unfold low
      rw [Nat.gcd_eq_left d,Nat.div_self (by positivity)]
    unfold allowance
    rw [one,one_mul,e,one_pow,Nat.div_one]
    omega
  have l : unused X Y ≤ unused X Y * allowance X Y :=
    Nat.le_mul_of_pos_right _ (by unfold allowance; positivity)
  have d : unused X Y ∣ X := (unused_dvd X Y).trans (Nat.gcd_dvd_left X Y)
  refine ⟨by omega,fun odd => ?_⟩
  by_contra! less
  exact odd ((show unused X Y = 2 by omega) ▸ d)

private theorem relax {x y X Y D : ℕ} (hx : 0 < x) (hy : 0 < y) (hX : 1 < X)
    (same : x.primeFactors = y.primeFactors) (mid : X.primeFactors = Y.primeFactors)
    (par : 2 ∣ y → ¬ 2 ∣ X)
    (test : 17*(D^2*(unused x y*unused X Y)) ≤ 18*(x.gcd y)^2) :
    17*D^2 ≤ coefficient y * (x.gcd y)^2 * allowance X Y := by
  have m := inner hX mid
  have pay : 18 ≤ coefficient y * unused x y * (unused X Y * allowance X Y) := by
    have e := outer hx hy same
    by_cases two : 2 ∣ y
    · rw [ite_eq_left two] at e
      exact Nat.mul_le_mul e (m.2 (par two))
    rw [ite_eq_right two] at e
    exact le_trans (by decide : 18 ≤ 17*2) (Nat.mul_le_mul e m.1)
  have l : 0 < unused x y := unused_pos hx
  have r : 0 < unused X Y := unused_pos (by omega)
  apply Nat.le_of_mul_le_mul_right (c:=unused x y*unused X Y) _ (Nat.mul_pos l r)
  rw [mul_assoc 17]
  exact test.trans ((Nat.mul_le_mul_right ((x.gcd y)^2) pay).trans_eq (by ac_rfl))

theorem first_implies_allowance {a b : ℕ} (ha : 1 < a) (lt : a < b) (six : 6 ∣ b-a)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (test : 17*(b-a)^2 ≤ 18 * (min (a.gcd b) ((a+1).gcd (b+1)))^2 *
      (a^2).gcd b * ((a+1)^2).gcd (b+1)) :
    17 * gap a b ^ 2 ≤
      min (coefficient b * (a.gcd b)^2 * allowance (a+1) (b+1))
        (coefficient (b+1) * ((a+1).gcd (b+1))^2 * allowance a b) := by
  have ap : 0 < a := by omega
  have h := (first_condition ap lt).mp test
  rw [first_exact ap lt] at h
  apply le_min
  · apply relax ap (by omega) (by omega) left right (by omega)
    exact h.trans (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (min_le_left _ _) 2))
  · apply relax (by omega) (by omega) ha right left (by omega)
    rw [mul_comm (unused (a+1) (b+1))]
    exact h.trans (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (min_le_right _ _) 2))

#print axioms first_implies_allowance
end ErdosWoods.Three.Benelux.Shared
