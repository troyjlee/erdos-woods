import Three.Orders.Bound
import Mathlib.Tactic.LinearCombination

/-!
# Dropping a positive Y degree in a stable module

The top two coefficients suffice. If the leading cancellation also
killed the next coefficient, the derivative of a polynomial would
have degree congruent to minus one modulo the characteristic.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

theorem derivative_top [CharP K p] {a : K[X]} (nz : derivative a ≠ 0) :
    ¬ p ∣ (derivative a).natDegree + 1 := by
  intro h
  have z := (CharP.cast_eq_zero_iff K p _).mpr h
  rw [Nat.cast_add,Nat.cast_one] at z
  apply leadingCoeff_ne_zero.mpr nz
  rw [leadingCoeff,coeff_derivative,z,mul_zero]

private theorem obstruction [CharP K p] (hp : 2 ≤ p) {a : K[X]} (ha : a ≠ 0)
    (b : K[X]) {m : ℕ} (hm : 0 < m) (lt : m < p) :
    a * (derivative b - X^(p-1)*(a * (m:K[X]))) - derivative a * b ≠ 0 := by
  intro hz
  have k : (m:K) ≠ 0 := fun h =>
    lt.not_ge (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff K p m).mp h))
  have neg : C ((↑(p-1:ℕ)):K) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),CharP.cast_eq_zero K p,Nat.cast_one,zero_sub,
      map_neg,map_one]
  have identity : derivative (a^(p-1)*b) = C (m:K) * (a^p*X^(p-1)) := by
    rw [derivative_mul,derivative_pow,neg,show p-1-1 = p-2 by omega,
      show a^(p-1) = a^(p-2)*a from by rw [← pow_succ,show p-2+1=p-1 by omega],
      show a^p = a^(p-2)*a^2 from by rw [← pow_add,Nat.sub_add_cancel hp],map_natCast]
    linear_combination a^(p-2) * hz
  have nz := mul_ne_zero (pow_ne_zero p ha) (pow_ne_zero (p-1) (X_ne_zero (R:=K)))
  have d := derivative_top (p:=p) (a:=a^(p-1)*b)
    (by rw [identity]; exact mul_ne_zero (C_ne_zero.mpr k) nz)
  rw [identity,natDegree_C_mul k,natDegree_mul (pow_ne_zero _ ha) (pow_ne_zero _ X_ne_zero),
    natDegree_pow,natDegree_X_pow,add_assoc,Nat.sub_add_cancel (by omega : 1 ≤ p)] at d
  exact d (dvd_add (dvd_mul_right _ _) (dvd_refl _))

/-- A combination of the row and its derivative cancelling the leading term. -/
def drop (p : ℕ) (f : K[X]) (P : K[X][Y]) : K[X][Y] :=
  C P.leadingCoeff * step p f P - C (f * derivative P.leadingCoeff) * P

theorem drop_degree (p : ℕ) (f : K[X]) (pos : 0 < P.natDegree) :
    (drop p f P).natDegree < P.natDegree := by
  have h : (drop p f P).natDegree ≤ P.natDegree := by
    apply (natDegree_sub_le ..).trans
    exact max_le ((natDegree_C_mul_le ..).trans (step_degree ..)) (natDegree_C_mul_le ..)
  apply lt_of_le_of_ne h
  intro eq
  have ne : drop p f P ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at eq
    omega
  apply leadingCoeff_ne_zero.mpr ne
  rw [leadingCoeff,eq,drop,coeff_sub,coeff_C_mul,coeff_C_mul,step_top,coeff_natDegree]
  ring

theorem drop_ne [CharP K p] (hp : 2 ≤ p) (hf : f ≠ 0) (pos : 0 < P.natDegree)
    (small : P.natDegree < p) : drop p f P ≠ 0 := by
  have nz : P ≠ 0 := by rintro rfl; simp at pos
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have a := obstruction hp (leadingCoeff_ne_zero.mpr nz) (P.coeff m) pos small
  intro h
  have e := congrArg (fun F : K[X][Y] => F.coeff m) h
  change (drop p f P).coeff m = (0:K[X][Y]).coeff m at e
  rw [drop,coeff_sub,coeff_C_mul,coeff_C_mul,step_coeff,← Nat.succ_eq_add_one,
    ← hm,coeff_natDegree,coeff_zero,← Nat.cast_succ,← hm] at e
  apply mul_ne_zero hf a
  linear_combination e

#print axioms drop_ne
end ErdosWoods.Three.Orders
