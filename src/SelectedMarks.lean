import SelectedFlags

/-!
# Evaluation marks for the independent orders

Use the powers 1 and 5 of the twelfth root in the two columns. The
interval of multiplicity two has already been included in the mass of
the first slot. All rows are nonzero even at the negative ratios.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral

namespace Selected

def slots (s : Size) (b : Bool) : Finset Slot :=
  s.slots.toFinset.filter (fun x => x.k = power b)

@[simp] theorem mem_slots {s : Size} {b : Bool} {x : Slot} :
    x ∈ slots s b ↔ x ∈ s.slots ∧ x.k = power b := by simp [slots]

theorem nodup (s : Size) : s.slots.Nodup := by cases s <;> decide +kernel

theorem combine (s : Size) (f : Slot → ℝ) :
    ∑ b, ∑ x ∈ slots s b, f x = (s.slots.map f).sum := by
  unfold slots
  rw [Fintype.sum_bool,sum_filter,sum_filter,← sum_add_distrib,← List.sum_toFinset f (nodup s)]
  refine sum_congr rfl fun x hx => ?_
  rcases Slot.ranges (List.mem_toFinset.mp hx) with h|h <;> simp [power,h.1]

theorem direct_ne {q : Ratio} {s : Size} {x : Slot} (hq : q.Primitive)
    (small : 2^s.cut*q.a ≤ q.b) (hx : x ∈ s.slots) : x.direct q.value ≠ 0 := by
  apply x.marked hx (Rat.castHom ℂ)
  exact Ratio.norm_value hq small

end Selected

namespace Radicals
open Selected

variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)

def mark (x : Slot) : Fin 2 → E :=
  row (r.z^x.k) (r.U^x.k * x.direct (t:E)) (x.reversed (t:E))

def selectedMarks (s : Size) : Marks E Slot where
  slots := Selected.slots s
  row _ := r.mark
  mass _ x := x.mass s
  nonneg _ _ hx := by exact_mod_cast (Slot.mass_pos (mem_slots.mp hx).1).le

theorem selectedMarks_total (s : Size) :
    (r.selectedMarks s).total = (totalMass s:ℝ) := by
  unfold Marks.total Marks.column selectedMarks totalMass
  dsimp only
  rw [Selected.combine,rat_sum]

theorem slot_det {s : Size} {x : Slot} (hx : x ∈ s.slots) :
    (r.z^x.k)⁻¹-r.z^x.k = r.z⁻¹-r.z := by
  rcases Slot.ranges hx with h|h
  · rw [h.1,pow_one]
  have hz := r.prim.ne_zero (by decide)
  have eq : r.z ^ 5 = -r.z⁻¹ := by field_simp; linear_combination r.neg
  rw [h.1,eq,inv_neg,inv_inv]
  ring

theorem slot_nonsingular {s : Size} {x : Slot} (hx : x ∈ s.slots)
    (a b : E) (ha : a ≠ 0) : row (r.z^x.k) a b ≠ 0 := by
  intro h
  have he := split_det (r.z^x.k) a b 0 1
  simp only [h,Pi.zero_apply,zero_mul,sub_zero,mul_one,mul_zero,r.slot_det hx] at he
  exact mul_ne_zero ha r.signed_det he.symm

theorem marked_det {s : Size} {x : Slot} (hx : x ∈ s.slots) {w : E} (hw : w^12 = 1) :
    r.mark x 0 * flag (r.z^x.k) (w^x.k) 1 - r.mark x 1 * flag (r.z^x.k) (w^x.k) 0 =
      w^x.k * x.residue (r.U / w) * (r.z⁻¹-r.z) := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have div : (r.U/w)^12 = (t:E) := by rw [div_pow,r.root,hw,div_one]
  rw [mark,flag,split_det,r.slot_det hx,Slot.residue,div,div_pow]
  field_simp

variable {q : Ratio}

theorem mark_ne (r : Radicals q.value E) {s : Size} {x : Slot}
    (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) (hx : x ∈ s.slots) :
    r.mark x ≠ 0 := by
  have hu : r.U ≠ 0 := by
    intro h
    have hr := r.root
    rw [h,zero_pow (by decide)] at hr
    exact Rat.cast_ne_zero.mpr (value_ne hq) hr.symm
  have hd : x.direct (q.value:E) ≠ 0 := by
    have eq : ((x.direct q.value:ℚ):E) = x.direct (q.value:E) :=
      x.map_direct (Rat.castHom E) q.value
    rw [← eq]
    exact Rat.cast_ne_zero.mpr (direct_ne hq small hx)
  exact r.slot_nonsingular hx _ _ (mul_ne_zero (pow_ne_zero _ hu) hd)

end Radicals
#print axioms Radicals.selectedMarks_total
#print axioms Radicals.mark_ne
#print axioms Radicals.marked_det
end ErdosWoods.Comparison.Orders
