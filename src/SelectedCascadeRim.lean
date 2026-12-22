import SelectedCascadeFreeze
import SelectedCascadeCompensated
/-! The root output and quadratic term in the normalized Hermite weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

namespace Sheet
open Gate
variable {B : Board D} (g : Sheet B N)

variable (r : ℝ) (m : D → ℝ) (v : Point D N → ℂ)
def radius (i : Point D N) : ℝ := Fin.cases
  (r * g.lead i.1 / √(m i.1))
  (fun j => r * g.factor (i.1,j)) i.2

def badge (d : D) := (√(m d):ℂ) * (g.lead d : ℂ)⁻¹ * v (root d)

structure Rim : Prop where
  pos : 0 < r
  lt : r < 1
  mass : ∀ d, 0 < m d
  norm : ∀ i, ‖v i‖ = g.radius r m i

theorem radius_pos (hr : 0 < r) (hm : ∀ d, 0 < m d) :
    ∀ i, 0 < g.radius r m i := by
  apply hop_cases
  · intro d
    simpa [radius,root] using div_pos (mul_pos hr (g.lead_pos d)) (sqrt_pos.mpr (hm d))
  intro e
  simpa [radius,dst] using mul_pos hr (g.factor_pos e)

namespace Rim
variable {g r m v} (h : g.Rim r m v)
include h

theorem leg (e : Hop D N) : ‖g.leg v e‖ = r := by
  rw [Sheet.leg,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (g.factor_pos e),h.norm]
  simp [radius,dst,mul_left_comm,inv_mul_cancel₀ (g.factor_pos e).ne']

theorem badge (d : D) : ‖g.badge m v d‖ = r := by
  have hm := sqrt_pos.mpr (h.mass d)
  have hl := g.lead_pos d
  rw [Sheet.badge,norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hm,abs_of_pos hl,h.norm]
  simp only [radius,root,Fin.cases_zero]
  field_simp

theorem damping : Damping (g.line v) r := Trail.damp h.leg h.pos.le h.lt

theorem socket : Socket (g.line v) (heads (g.badge m v)) r :=
  Trail.socket h.leg h.badge h.pos.le h.lt

end Rim

theorem quad :
    Hermite.weight m ((g.unitKit v).hessian v 1) =
      g.A.gate.quadratic (heads (g.badge m v)) (g.line v) := by
  ext d e
  simp [quadratic,mul_apply,heads,mul_ite,ite_mul,Hermite.weight,Kit.hessian,unitKit,badge]
  ring

theorem read (h : g.Rim r m v) (x) :
    Hermite.center m ((g.unitKit v).output B v 1 x (star x)) =
      g.A.gate.target (heads (g.badge m v)) (g.line v) (g.A.enter x) := by
  funext d
  rw [Hermite.center,g.output v x h.damping d,target,heads_apply,badge]
  ring

#print axioms read
end Sheet
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
