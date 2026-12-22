import SelectedCascadeThicken
import SelectedCascadeSettle
/-! Homogeneity of the full payment, including the two endpoint contributions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Matrix Jacobi Jacobi.Trail
namespace Gauge

variable {D I : Type} {Y : I → Type}
  [Fintype D] [Fintype I] [∀ i, Fintype (Y i)]
  (e : (Σ i, Y i) ≃ D) {b : D → Band}


open Carriers
variable (g : Gauge b) {a t : ℝ} (ht : 0 < t) (ha : 0 < a) (f : D → Band)
    (hd : ∀ i, f i = (b i).scale a ha)

def paid {X : Type} [Finite X] (z : X → D → ℂ) (p q : D → ℝ) :=
  g.moment z + ∑ i, vertex (p i) (q i) (g.L i i) (g.U i i)

include ht in
theorem amplify_vertex (i : D) :
    vertex (t * (b i).lo⁻¹) (t * (b i).hi⁻¹) ((√t)*g.L i i) ((√t)⁻¹*g.U i i) =
      t * vertex (b i).lo⁻¹ (b i).hi⁻¹ (g.L i i) (g.U i i) := by
  have hs := (sqrt_pos.mpr ht).ne'
  have h₁ := inv_pos.mpr (b i).pos
  have h₂ := inv_pos.mpr ((b i).pos.trans (b i).lt)
  simp only [vertex,fuel,log_mul ht.ne' h₁.ne',log_mul ht.ne' h₂.ne',
    log_mul hs (g.posL i).ne',log_mul (inv_ne_zero hs) (g.posU i).ne',log_inv,log_sqrt ht.le]
  ring

theorem paid_eq {X : Type} [Finite X] (z : X → D → ℂ) :
    g.paid z (fun i => (b i).lo⁻¹) (fun i => (b i).hi⁻¹) = g.node z := by
  simp only [paid,node,vertex,fuel,factor,sum_sub_distrib,←sum_div]
  ring

theorem thicken_paid {X : Type} [Finite X] (z : X → D → ℂ) :
    (g.thicken ht ha f hd).paid z (fun i => t * (b i).lo⁻¹)
        (fun i => t * (b i).hi⁻¹) = t * g.node z := by
  rw [←paid_eq, paid, paid, thicken_moment, mul_add, mul_sum]
  simp only [thicken,Matrix.smul_apply,smul_eq_mul,amplify_vertex g ht]

#print axioms thicken_paid
end Gauge
end ErdosWoods.Comparison.Orders.Cascade
