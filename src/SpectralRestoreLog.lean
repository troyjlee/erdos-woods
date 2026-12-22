import SpectralRestore

/-!
# Logarithmic volume bound for each restored row

Each diagonal logarithm is bounded by the actual pivot logarithm
plus one. This uniform allowance is harmless after summing over
all rows and levels and dividing by the cubic moment.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {n : ℕ}

open NumberField
variable [CharZero E]

open Real
namespace Tuning
variable (T : Tuning n A) (σ : E →+* ℂ)
omit [CharZero E] in
theorem exact_log (hd : A.det ≠ 0) (i : Rows n) :
    Real.log ‖σ (T.restore i i)‖ = (2 * (i.val:ℝ) - n) * Real.log ‖σ T.x‖ +
      (n - (i.val:ℝ)) * Real.log ‖σ A.det‖ - Real.log (roundSize i) := by
  have hx := (map_ne_zero_iff _ σ.injective).mpr T.nz
  have he := (map_ne_zero_iff _ σ.injective).mpr hd
  have hx' := norm_pos_iff.mpr hx
  have he' := norm_pos_iff.mpr he
  have hr : 0 < (roundSize i:ℝ) := by exact_mod_cast round_pos i
  rw [diagonal_eq,map_mul,map_mul,map_pow,map_pow,map_inv₀,map_div₀,map_natCast,norm_mul,
    norm_mul,norm_pow,norm_pow,norm_inv,norm_div,Complex.norm_natCast,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_div he'.ne' hx'.ne',log_inv,Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  ring

omit [CharZero E] in
theorem log_control (hd : A.det ≠ 0) (i : Rows n) :
    Real.log ‖σ (T.restore i i)‖ ≤ Real.log (√(pivotSq n (A.map σ) i)) + 1 := by
  have hd' : (A.map σ).det ≠ 0 := by
    rw [← σ.mapMatrix_apply,← σ.map_det]
    exact (map_ne_zero_iff _ σ.injective).mpr hd
  have hr := log_le_log (size_pos i) (round_ge i)
  rw [sizeOfRow,log_sqrt (Nat.cast_nonneg _)] at hr
  have hi : |2 * (i.val:ℝ) - n| ≤ (n:ℝ)+1 := by
    have h : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩
  have hf := mul_le_mul hi (T.log σ).le (abs_nonneg _) (by positivity)
  rw [← abs_mul,mul_one_div_cancel (by positivity : (n:ℝ)+1 ≠ 0),root,
    log_sqrt (firstSq_pos _ hd').le] at hf
  rw [exact_log _ _ hd i,log_pivot _ _ hd',show (A.map σ).det = σ A.det from (σ.map_det _).symm]
  linarith [(abs_le.mp hf).2]

#print axioms log_control
end Tuning
end ErdosWoods.Comparison.Orders.Symmetric
