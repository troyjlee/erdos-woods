import SelectedTransport
import SelectedPrice

/-!
# Pulling the two columns back along all absolute lifts

The split metric follows the cyclotomic parameter up to inversion.
Pulling an evaluation row back by the inverse automorphism therefore
preserves its relative height. The two flags have the same height even
when a projective representative over the quadratic field is used.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset Selected ErdosWoods.Comparison.Four.Spectral
open scoped Classical

variable {t : ℚ} {E : Type*} [Field E] [NumberField E]
  (r : Radicals t E) (g : Gal(E/ℚ))

theorem lifted_height (x : Fin 2 → E) :
    height r.z (fun i => g.symm (x i)) = height (r.z ^ power (r.col g)) x := by
  have h := height_map g.toRingEquiv.toRingHom r.z (fun i => g.symm (x i))
  have hm : g.toRingEquiv.toRingHom ∘ (fun i => g.symm (x i)) = x :=
    funext fun i => g.apply_symm_apply _
  rw [hm] at h
  rw [← h]
  change height (g r.z) x = _
  rcases r.action g with e|e
  · rw [e]
  rw [e,height_inv]

theorem lifted_mark {x : Slot} {s : Size} (hx : x ∈ slots s (r.col g)) :
    height r.z (fun i => g.symm (r.mark x i)) = height (r.z ^ x.k) (r.mark x) := by
  rw [r.lifted_height,(mem_slots.mp hx).2]

theorem column_det : (r.z ^ power (r.col g))⁻¹ - r.z ^ power (r.col g) ≠ 0 := by
  have h := (map_ne_zero_iff g g.injective).mpr r.signed_det
  rw [map_sub,map_inv₀] at h
  rcases r.action g with e|e
  · rwa [e] at h
  rw [e,inv_inv] at h
  exact fun eq => h (sub_eq_zero.mpr (sub_eq_zero.mp eq).symm)

theorem lifted_flag {w : E} (hw : w ^ 12 = 1) :
    height r.z (fun i => g.symm (flag (r.z ^ power (r.col g)) (w ^ power (r.col g)) i)) =
      height r.z (flag r.z w) := by
  let x := flag r.z w
  let y := flag (r.z ^ power (r.col g)) (w ^ power (r.col g))
  have hx : x ≠ 0 := r.nonzero w 1 (Or.inr one_ne_zero)
  have hx' : (fun i => g (x i)) ≠ 0 := by
    intro e
    apply hx
    exact funext fun i => (map_eq_zero_iff g g.injective).mp (congrFun e i)
  have hy : y ≠ 0 := by
    intro e
    have h := coordinates_row (r.column_det g) (w ^ power (r.col g)) 1
    change coordinates _ y = _ at h
    rw [e] at h
    simpa [coordinates] using congrFun h 1
  have h := height_aligned (r.column_det g) hx' hy (r.flag_action g w hw)
  rw [r.lifted_height,h]
  simpa only [AlgEquiv.symm_apply_apply] using
    (r.lifted_height g (fun i => g (x i))).symm

variable [IsGalois ℚ E]

theorem lifted_flag_representative (w : E) (hw : w ^ 12 = 1) :
    ∃ v : Fin 2 → r.coeff, v ≠ 0 ∧ aligned (flag r.z w) (fun i => (v i:E)) ∧
      ∀ a : Gal(E/ℚ),
        height (r.z ^ power (r.col a)) (fun i => a (v i:E)) = log 2 / 2 := by
  obtain ⟨v,hv,h,hv'⟩ := r.flag_height_descent w hw
  refine ⟨v,hv,h,fun a => ?_⟩
  rw [← r.lifted_height]
  simpa only [AlgEquiv.symm_apply_apply] using hv'

variable {q : Ratio}

theorem lifted_marks_total (r : Radicals q.value E) (s : Size) :
    (∑ a : Gal(E/ℚ), ∑ x ∈ (r.selectedMarks s).slots (r.lifts.col a),
      (r.selectedMarks s).mass (r.lifts.col a) x *
        height r.z (fun i => a.symm ((r.selectedMarks s).row (r.lifts.col a) x i))) =
      (r.lifts.degree : ℝ) * ∑ b, r.markHeight s b := by
  rw [← r.lifts.sum (r.markHeight s)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x hx => ?_
  exact congrArg ((x.mass s : ℝ) * ·) (r.lifted_mark a hx)

#print axioms lifted_marks_total
#print axioms lifted_flag
#print axioms lifted_flag_representative
end ErdosWoods.Comparison.Orders.Radicals
