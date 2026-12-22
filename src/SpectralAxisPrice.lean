import SpectralAxisFee

/-!
# The exact cost of a fixed conjugate pair
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix Filter OAI.NumberTheory.Beal
open scoped Topology Matrix ComplexConjugate
open Trace
namespace Axis
variable {D : Type} {u : D → Bool} {B : D → Band} {i j : D}

variable [Fintype D]

def total (B : D → Band) := ∑ i, (B i).width
def gamma (u : D → Bool) (B : D → Band) := ∑ i, ∑ j, pair u B i j

def price (B : D → Band) (g : Gauge B) := (∑ i, linear (B i)) - g.factor

theorem price_eq (h : Apart u B) :
    (∑ i, linear (B i)) - pivots u B = gamma u B + total B * log (2*π)/2 := by
  classical
  simp only [pivots,gamma,pair_eq h,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    correction,sum_sub_distrib,←sum_div,←sum_mul,total]
  ring

theorem fixed (h : Apart u B) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Gauge B, price B g ≤ gamma u B + total B * log (2*π)/2 + ε ∧
      ∀ z : ℂ, g.value (signal u z) = total B * ‖z‖^2 := by
  obtain ⟨g,hg,hv⟩ := reference h he
  refine ⟨g,?_,hv⟩
  rw [price,←price_eq h]
  linarith only [hg]

theorem total_nonneg (B : D → Band) : 0 ≤ total B :=
  sum_nonneg fun _ _ => Band.width_pos _ |>.le

theorem node (g : Gauge B) {X : Type} [Finite X] (z : X → D → ℂ) :
    g.node z = g.moment z + price B g := by
  rw [Gauge.node,price,← add_sub_assoc]
  rw [sum_div]
  rfl

#print axioms fixed
end Axis
end ErdosWoods.Comparison.Orders.Cascade
