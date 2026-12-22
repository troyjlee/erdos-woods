import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# A finite sine transform for the carry calculation

For a positive period H, use twice the odd Hurwitz zeta functions on
the residues. The matrix in their functional equation is symmetric.
Taking its scalar product against the values at 1 and differentiating
gives the only reflection identity needed for the trace profile.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Complex HurwitzZeta
variable {H : ℕ} [NeZero H]

def G := Real.eulerMascheroniConstant + Real.log (2 * Real.pi)

def Z (r : ZMod H) (s : ℂ) := 2 * hurwitzZetaOdd (ZMod.toAddCircle r) s

theorem diff_Z (r : ZMod H) : Differentiable ℂ (Z r) :=
  (differentiable_hurwitzZetaOdd _).const_mul _

@[simp] theorem Z_trivial (s : ℂ) : Z (0:ZMod H) s = 0 := by
  have h := hurwitzZetaOdd_neg 0 s
  rw [neg_zero] at h
  rw [Z,map_zero,neg_eq_self.mp h.symm,mul_zero]

def sine (r k : ZMod H) : ℂ :=
  (ZMod.stdAddChar (r*k) - ZMod.stdAddChar (-r*k)) / (2 * I)

theorem sine_symm (r k : ZMod H) : sine r k = sine k r := by
  rw [sine,sine,neg_mul,neg_mul,mul_comm r]

theorem sine_odd (r : ZMod H) : Function.Odd (sine r) := by
  intro k
  rw [sine,sine,mul_neg,mul_neg,neg_mul,neg_neg,← neg_div,neg_sub]

theorem sine_L (r : ZMod H) (s : ℂ) : sinZeta (ZMod.toAddCircle r) s =
    (H:ℂ)^(-s) * ∑ k : ZMod H, sine r k * hurwitzZetaOdd (ZMod.toAddCircle k) s := by
  rcases eq_or_ne r 0 with h|h
  · subst r
    simp [sine,sinZeta_eq]
  rw [← ZMod.LFunction_def_odd (sine_odd r),sinZeta_eq,← map_neg,
    ← ZMod.LFunction_stdAddChar_eq_expZeta r s (.inl h),
    ← ZMod.LFunction_stdAddChar_eq_expZeta (-r) s (.inl (neg_ne_zero.mpr h))]
  simp only [ZMod.LFunction,sine,← mul_sub,← sum_sub_distrib,div_mul_eq_mul_div,
    sub_mul,← sum_div,mul_div_assoc]

def factor (H : ℕ) (s : ℂ) :=
  2 * (2 * (Real.pi:ℂ)) ^ (-s) * (H:ℂ)^(-s) * Gamma s * sin (Real.pi * s / 2)

theorem functional (r : ZMod H) {s : ℂ} (hs : 0 < s.re) :
    Z r (1-s) = factor H s * ∑ k : ZMod H, sine r k * Z k s := by
  have h (n : ℕ) : s ≠ -n := by
    intro e
    rw [e,neg_re,natCast_re] at hs
    exact hs.not_ge (neg_nonpos.mpr (Nat.cast_nonneg _))
  simp only [Z,factor,hurwitzZetaOdd_one_sub _ h,sine_L]
  simp_rw [show ∀ a b : ℂ, a * (2*b) = 2*(a*b) by intros;ring,← mul_sum]
  ring

theorem factor_deriv (H : ℕ) [NeZero H] :
    HasDerivAt (factor H) (-(G + Real.log H : ℝ) * (factor H 1)) 1 := by
  have hs := (((hasDerivAt_id' (1:ℂ)).const_mul (Real.pi:ℂ)).div_const 2).csin
  have he (a : ℂ) (ha : a ≠ 0) : HasDerivAt (fun s : ℂ => a ^ (-s))
      (a ^ (-(1:ℂ)) * log a * (-1)) 1 :=
    (hasDerivAt_id' (1:ℂ)).neg.const_cpow (.inl ha)
  have h₁ := (he (2 * (Real.pi:ℂ)) (by exact_mod_cast
    (by positivity : 2 * Real.pi ≠ 0))).const_mul 2
  have h₂ := he (H:ℂ) (NeZero.ne _)
  convert ((h₁.mul h₂).mul Complex.hasDerivAt_Gamma_one).mul hs using 1
  · rfl
  simp only [Pi.mul_apply,factor,G,ofReal_add,ofReal_log (by positivity : 0 ≤ 2 * Real.pi),
    ofReal_log (Nat.cast_nonneg H),ofReal_mul,ofReal_ofNat,ofReal_natCast,
    mul_one,Complex.cos_pi_div_two,Gamma_one]
  ring

theorem derivative_identity (r : ZMod H) :
    deriv (Z r) 0 =
      (G + Real.log H : ℝ) * Z r 0 -
        factor H 1 * ∑ k : ZMod H, sine r k * deriv (Z k) 1 := by
  have h : HasDerivAt (fun s => ∑ k : ZMod H, sine r k * Z k s)
      (∑ k : ZMod H, sine r k * deriv (Z k) 1) 1 :=
    HasDerivAt.fun_sum fun k _ => ((diff_Z k 1).hasDerivAt).const_mul _
  have h₁ : HasDerivAt (fun s => Z r (1-s)) (deriv (Z r) (1-1) * (-1)) 1 :=
    ((diff_Z r _).hasDerivAt.comp 1 ((hasDerivAt_id' (1:ℂ)).const_sub 1))
  have h₂ := ((factor_deriv H).mul h).congr_of_eventuallyEq
    (f₁ := fun s : ℂ => Z r (1-s)) (by
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
        (show 0 < (1:ℂ).re by simp))] with s hs using functional r hs)
  have eq := h₁.unique h₂
  have e := functional r (s:=1) (by simp)
  rw [sub_self] at e eq
  rw [e]
  linear_combination -eq

theorem reflected (H : ℕ) [NeZero H] :
    (∑ r : ZMod H, deriv (Z r) 0 * Z r 1) =
      ∑ r : ZMod H, Z r 0 * ((G + Real.log H : ℝ) * Z r 1 - deriv (Z r) 1) := by
  have e (r : ZMod H) : Z r 0 = factor H 1 * ∑ k, sine r k * Z k 1 := by
    simpa only [sub_self] using functional r (s:=1) (by simp)
  simp only [derivative_identity,sub_mul,mul_sub,sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  simp only [e,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sine_symm]; ring

end ErdosWoods.Comparison.Orders.Trace
