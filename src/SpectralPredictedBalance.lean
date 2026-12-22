import SpectralMatchedTotal

/-!
# Balance of forward, reverse and midpoint predictions

Both the original coordinates and the extra unmarked coordinates have
cardinality N. Half of their total common shift is thus H times N times
the width. The unmarked endpoint has that same cost.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {R : Type} [Fintype R] (γ J h : R → ℝ) (H b : ℝ)

def forward := ∑ i, h i * (b + γ i - J i)

def backward (u : R → ℝ) (ε : ℝ) :=
  ∑ i, (H-h i) * (b + γ i + u i + ε)

def commonShift (R : Type) [Fintype R] (H b : ℝ) := H * Fintype.card R * b

theorem predicted_balance (u : R → ℝ) (ε : ℝ) (hc : ∑ i, γ i = ∑ i, J i) :
    forward γ J h b + backward γ h H b u ε =
      commonShift R H b + credits J h H + credits u h H + credits (fun _ => ε) h H := by
  have he : commonShift R H b = ∑ _i : R, H*b := by
    rw [commonShift,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hz : (∑ i, H*(γ i - J i)) = 0 := by
    rw [←Finset.mul_sum,sum_sub_distrib,hc,sub_self,mul_zero]
  rw [he,← add_zero (_ + credits (fun _ => ε) h H),← hz]
  simp only [forward,backward,credits,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem balance_le (u : R → ℝ) (ε : ℝ) (hc : ∑ i, γ i = ∑ i, J i)
    {a c : ℝ} (ha : credits J h H / 2 ≤ a) (hc' : credits u h H / 2 ≤ c) :
    forward γ J h b + backward γ h H b u ε ≤
      commonShift R H b + 2*(a+c) + credits (fun _ => ε) h H := by
  linarith only [predicted_balance γ J h H b u ε hc,ha,hc']

#print axioms balance_le

end ErdosWoods.Comparison.Orders.Metric
