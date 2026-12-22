import SpectralGrowth

/-!
# Sublinear logarithmic cost of fixed-depth packet matrices
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Settings.Presentation
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Rows rowBound)
open Selected Discount Filtration Filtration.Clip Filter
open scoped Classical Topology

variable (E : Type) [Field E] [NumberField E] (s : Size) (n K : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J)

def factor : ℝ := 2 * (Design.count (Class E s) n K:ℝ)

theorem factor_pos : 0 < factor E s n K := by unfold factor Design.count Design.rawCount; positivity

theorem factor_bound (m : ℕ) :
    copies E s n K m * (m:ℝ)^2 ≤ J (2*m) * factor E s n K := by
  have hp := mul_le_mul_of_nonneg_right (Symmetric.J_bound (2*m))
    (Nat.cast_nonneg (α:=ℝ) (Design.count (Class E s) n K))
  have hj : 0 ≤ J (2*m) * Design.count (Class E s) n K := by unfold J; positivity
  simp only [copies,factor,Rows,Fintype.card_fin,Symmetric.rank,Nat.cast_add,Nat.cast_one,
    Nat.cast_mul,Nat.cast_ofNat] at hp hj ⊢
  linarith only [hp,hj]

def allowance (C b m : ℕ) :=
  massCap E s n K m C b * (log (operatorBound E s n K m) + 1)

theorem allowance_small (C b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, allowance E s n K C b m ≤ J (2*m) * ε := by
  let c : ℝ := Fintype.card Gal(E/ℚ) * (layerCap C b:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh := (((log_operator E s n K).small.add (Trace.const_over 1)).const_mul
    (factor E s n K * c))
  rw [zero_add,mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with m hm hp
  have hlo := log_nonneg (operator_one E s n K m)
  let x := (log (operatorBound E s n K m) + 1) / (m:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have h : factor E s n K * c * x ≤ ε := by
    rw [← add_div] at hm
    exact hm.le
  have hj := (Symmetric.J_pos (by omega : 0 < 2*m)).le
  calc
    _ = (copies E s n K m * (m:ℝ)^2) * (c*x) := by
      unfold allowance massCap c x
      field_simp
    _ ≤ J (2*m) * factor E s n K * (c*x) :=
      mul_le_mul_of_nonneg_right (factor_bound E s n K m) (mul_nonneg hc hx)
    _ ≤ _ := by
      rw [mul_assoc,← mul_assoc (factor E s n K)]
      exact mul_le_mul_of_nonneg_left h hj

#print axioms allowance_small
end ErdosWoods.Comparison.Orders.Radicals.Settings.Presentation
