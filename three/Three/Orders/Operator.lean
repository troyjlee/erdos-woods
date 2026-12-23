import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Tactic.Ring

/-!
# A derivation for the three roots of X³ − X

This is the differential operator in Section 3 of Hexagon 2612.05329v1.
We keep the coefficient ring K[X] separate from the second variable.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

def dx : Derivation K K[X][Y] K[X][Y] :=
  PolynomialModule.equivPolynomialSelf.compDer (derivative' (R:=K)).mapCoeffs

@[simp] theorem coeff_dx (P : K[X][Y]) (i : ℕ) :
    (dx P).coeff i = derivative (P.coeff i) := rfl

@[simp] theorem dx_C (c : K[X]) : dx (C c) = C (derivative c) := by
  ext i
  simp only [coeff_dx,coeff_C]
  split <;> simp

@[simp] theorem dx_Y : dx (Y : K[X][Y]) = 0 := by
  ext i
  simp only [coeff_dx,coeff_X,coeff_zero]
  split <;> simp

theorem dx_mul (P Q : K[X][Y]) : dx (P*Q) = P*dx Q + Q*dx P :=
  Derivation.leibniz ..

def step (p : ℕ) (f : K[X]) (P : K[X][Y]) : K[X][Y] :=
  C f * (dx P - C (X^(p-1)) * derivative P)

theorem step_coeff (p : ℕ) (f : K[X]) (P : K[X][Y]) (i : ℕ) :
    (step p f P).coeff i = f * (derivative (P.coeff i) -
      X^(p-1) * (P.coeff (i+1) * (i+1:K[X]))) := by
  rw [step,coeff_C_mul,coeff_sub,coeff_dx,coeff_C_mul,coeff_derivative]

theorem step_add (p : ℕ) (f : K[X]) (P Q : K[X][Y]) :
    step p f (P+Q) = step p f P + step p f Q := by
  simp only [step,map_add]
  ring

theorem step_scale (p : ℕ) (f c : K[X]) (P : K[X][Y]) :
    step p f (C c*P) = C c * step p f P + C (f*derivative c) * P := by
  simp only [step,dx_mul,dx_C,derivative_mul,derivative_C,map_mul]
  ring

theorem step_degree (p : ℕ) (f : K[X]) (P : K[X][Y]) :
    (step p f P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [step_coeff,coeff_eq_zero_of_natDegree_lt hi,coeff_eq_zero_of_natDegree_lt
    (show P.natDegree < i+1 by omega)]
  simp

theorem step_top (p : ℕ) (f : K[X]) (P : K[X][Y]) :
    (step p f P).coeff P.natDegree = f * derivative P.leadingCoeff := by
  rw [step_coeff,coeff_natDegree,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree)]
  simp

/-- Chain rule for translation in Y by a polynomial in X. -/
theorem dx_shift (P : K[X][Y]) (s : K[X]) :
    dx (P.comp (Y+C s)) = (dx P).comp (Y+C s) +
      C (derivative s) * (derivative P).comp (Y+C s) := by
  induction P using Polynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    simp only [add_comp,map_add,hP,hQ]
    ring
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    generalize C c * Y^n = F at ih ⊢
    simp only [mul_comp,X_comp,dx_mul,ih,map_add,dx_Y,dx_C,derivative_mul,derivative_X,
      add_comp,one_comp,zero_comp]
    ring

theorem step_shift (p : ℕ) (f s : K[X]) (P : K[X][Y]) :
    (step p f P).comp (Y+C s) =
    C f * dx (P.comp (Y+C s)) - C (f*(X^(p-1)+derivative s)) *
      derivative (P.comp (Y+C s)) := by
  rw [step,mul_comp,C_comp,sub_comp,mul_comp,C_comp,dx_shift,derivative_comp]
  simp only [map_add,derivative_X,derivative_C,add_zero,map_mul]
  ring

#print axioms step_shift
end ErdosWoods.Three.Orders
