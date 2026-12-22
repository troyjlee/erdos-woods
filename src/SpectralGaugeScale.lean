import SpectralAxisPrice

/-!
# Scaling a gauge by the common log length of the batch
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix OAI.NumberTheory.Beal Filter
open scoped Classical Matrix ComplexConjugate Topology
variable {D : Type} [Fintype D] {B : D → Band}
namespace Gauge
variable (g : Gauge B) (Y : ℝ)

def rescale : Gauge B where
  G := exp (-2*Y) • g.G
  K := exp (-2*Y) • g.K
  L := exp (-Y) • g.L
  U := exp Y • g.U
  herm := by rw [transpose_smul,g.herm]
  symm := by rw [transpose_smul,g.symm]
  posL i := mul_pos (exp_pos _) (g.posL i)
  posU i := mul_pos (exp_pos _) (g.posU i)
  triangularL i j h := g.triangularL i j (fun e => h (by simp [e]))
  triangularU i j h := g.triangularU i j (fun e => h (by simp [e]))
  unit := by
    simp only [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←exp_add,g.unit]
    ring_nf
    simp
  schur := by
    simp only [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←exp_add,g.schur,
      smul_sub]
    ring_nf

theorem factor_rescale :
    (g.rescale Y).factor = g.factor - Axis.total B * Y := by
  rw [factor,factor,Axis.total,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [rescale,Matrix.smul_apply,smul_eq_mul,Band.width,one_div]
  rw [log_mul (exp_pos _).ne' (g.posL _).ne',log_mul (exp_pos _).ne' (g.posU _).ne',
    log_exp,log_exp]
  ring

theorem value_rescale (z : D → ℂ) :
    (g.rescale Y).value z = exp (-2*Y) * g.value z := by
  simp only [value,rescale,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_sub,mul_assoc]

theorem moment_rescale {X : Type} [Finite X] (z : X → D → ℂ) :
    (g.rescale Y).moment z = exp (-2*Y) * g.moment z := by
  simp only [moment,value_rescale]
  simp only [rescale,Matrix.smul_apply,smul_eq_mul]
  simp only [expect_eq_sum_div_card,←mul_sum]
  ring

theorem node_rescale {X : Type} [Finite X] (z : X → D → ℂ) :
    (g.rescale Y).node z = exp (-2*Y) * g.moment z + Axis.price B g + Axis.total B * Y := by
  rw [Axis.node,moment_rescale,Axis.price,Axis.price,factor_rescale]
  ring

#print axioms node_rescale
end Gauge
end ErdosWoods.Comparison.Orders.Cascade
