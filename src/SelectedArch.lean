import SelectedHeight
import Grid.Comparison.SixArch

/-!
# Archimedean height of a marked row

The inverse column basis recovers the two polynomial evaluations.
The norm estimate holds separately at every embedding of the full
splitting field, regardless of the sign of the ratio.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral

namespace Radicals
open Selected
variable {E : Type*} [Field E] [NumberField E] {s : Size} {x : Slot}
    {t : ℚ} (r : Radicals t E)

theorem mark_coordinates (hx : x ∈ s.slots) :
    coordinates (r.z^x.k) (r.mark x) =
      ![r.U^x.k * x.direct (t:E),x.reversed (t:E)] := by
  exact coordinates_row (by rw [r.slot_det hx]; exact r.signed_det) _ _

theorem mark_arch_eq (hx : x ∈ s.slots) (σ : E →+* ℂ) :
    archLog (r.z^x.k) (InfinitePlace.mk σ) (r.mark x) =
      log (‖(σ r.U)^x.k * x.direct ((σ r.U)^12)‖^2 +
        ‖x.reversed ((σ r.U)^12)‖^2)/2 := by
  rw [archLog,r.mark_coordinates hx]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    InfinitePlace.apply,map_mul,map_pow,x.map_direct,x.map_reversed]
  rw [← map_pow σ r.U 12,r.root,norm_mul,norm_pow]

variable {q : Ratio}

theorem mark_arch (r : Radicals q.value E) (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b)
    (hx : x ∈ s.slots) (w : InfinitePlace E) :
    archLog (r.z^x.k) w (r.mark x) ≤ log (x.archSq s)/2 := by
  have e : w.embedding r.U ^ 12 = (q.value:ℂ) := by
    rw [← map_pow,r.root,map_ratCast]
  have hu : w.embedding r.U ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at e
    exact Rat.cast_ne_zero.mpr (value_ne hq) e.symm
  have h : ‖(w.embedding r.U)^12‖ ≤ (eps s:ℝ) := by
    rw [e]
    exact Ratio.norm_value hq small
  have bound := (r.mark_arch_eq hx w.embedding).trans_le (Slot.arch_log hx hu h)
  simpa using bound

theorem mark_archHeight (r : Radicals q.value E) (hq : q.Primitive)
    (small : 2^s.cut*q.a ≤ q.b) (hx : x ∈ s.slots) :
    archHeight (r.z^x.k) (r.mark x) ≤ log (x.archSq s)/2 := by
  calc
    _ ≤ ∑ w : InfinitePlace E, (Place.inf w).weight * (log (x.archSq s)/2) :=
      sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (r.mark_arch hq small hx w) (Place.inf w).weight_pos.le
    _ = _ := by rw [← sum_mul,Place.sum_weight_inf,one_mul]

end Radicals
#print axioms Radicals.mark_archHeight
end ErdosWoods.Comparison.Orders
