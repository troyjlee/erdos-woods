import SpectralGaugeScale
import OrdersExpansion

/-!
# Perturb the two ends of every band without changing the quadratic data

The width correction is recorded as εY times a continuous divided difference.
This controls widening even when the logarithmic length Y is unbounded.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix OAI.NumberTheory.Beal Filter
open scoped Classical Matrix ComplexConjugate Topology
variable {D : Type} [Fintype D] {B : D → Band}
namespace Gauge
variable (g : Gauge B) (Y : ℝ)

def padded (e : ℝ) (he : 0 ≤ e) : Gauge (fun i => Tree.pad (B i) e he) where
  G := g.G
  K := g.K
  L := g.L
  U := g.U
  herm := g.herm
  symm := g.symm
  posL := g.posL
  posU := g.posU
  triangularL i j h := (g.triangularL i j h).imp_right
    (fun h => mul_lt_mul_of_pos_left h (exp_pos _))
  triangularU i j h := (g.triangularU i j h).imp_right
    (fun h => mul_lt_mul_of_pos_left h (exp_pos _))
  unit := g.unit
  schur := g.schur

def wide (B : D → Band) (e : ℝ) : ℝ :=
  ∑ i, (exp e * (B i).lo⁻¹ - exp (-e) * (B i).hi⁻¹)

def shift (e : ℝ) : ℝ :=
  (∑ i, (exp e * (B i).lo⁻¹ * (e + log (B i).lo⁻¹ - eulerMascheroniConstant) -
      exp (-e) * (B i).hi⁻¹ * (-e + log (B i).hi⁻¹ - eulerMascheroniConstant)) / 2) -
    ∑ i, (exp e * (B i).lo⁻¹ * log (g.L i i) + exp (-e) * (B i).hi⁻¹ * log (g.U i i))

theorem wide_zero : wide B 0 = Axis.total B := by
  simp [wide,Axis.total,Band.width,one_div]

theorem shift_zero : g.shift 0 = Axis.price B g := by
  simp [shift,Axis.price,Axis.linear,factor]

theorem wide_eq {e : ℝ} (he : 0 ≤ e) :
    Axis.total (fun i => Tree.pad (B i) e he) = wide B e := by
  simp only [wide,Axis.total,Band.width,Tree.pad,one_div,mul_inv,←exp_neg,neg_neg]

theorem shift_eq {e : ℝ} (he : 0 ≤ e) :
    Axis.price _ (g.padded e he) = g.shift e := by
  simp only [Axis.price,padded,Axis.linear,Tree.pad,factor,shift,mul_inv,←exp_neg,neg_neg]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [log_mul (exp_pos _).ne' (inv_pos.mpr (B i).pos).ne',
    log_mul (exp_pos _).ne' (inv_pos.mpr (B i).hi_pos).ne',log_exp,log_exp]

theorem wide_slope : ContinuousAt (dslope (wide B) 0) 0 := by
  rw [continuousAt_dslope_same]
  unfold wide
  fun_prop

theorem wide_mul (e : ℝ) :
    wide B e * Y = Axis.total B * Y + (e*Y) * dslope (wide B) 0 e := by
  have h := sub_smul_dslope (wide B) 0 e
  rw [sub_zero,smul_eq_mul,wide_zero] at h
  linear_combination -Y * h

theorem padded_node {e : ℝ} (he : 0 ≤ e) {X : Type} [Finite X] (z : X → D → ℂ) :
    ((g.padded e he).rescale Y).node z =
      exp (-2*Y) * g.moment z + g.shift e + Axis.total B * Y +
        (e*Y) * dslope (wide B) 0 e := by
  rw [node_rescale,shift_eq,wide_eq,wide_mul,←add_assoc]
  rfl

#print axioms padded_node

end Gauge
end ErdosWoods.Comparison.Orders.Cascade
