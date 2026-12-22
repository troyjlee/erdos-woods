import SelectedMarks
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# The two split bases and their finite metrics

The rows of Q are (1,z) and (1,1/z), so a row of coefficients acts on
the left. In the real columns take z to be respectively the primitive
twelfth root and its fifth power. Both changes of basis are isometries
for the finite sup norm.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral

namespace Selected
variable {E : Type*} [Field E]

def Q (z : E) : Matrix (Fin 2) (Fin 2) E := !![1,z;1,z⁻¹]

def coordinates (z : E) (x : Fin 2 → E) : Fin 2 → E :=
  ![(x 0*z⁻¹-x 1)/(z⁻¹-z), (x 1-x 0*z)/(z⁻¹-z)]

theorem det_Q (z : E) : (Q z).det = z⁻¹-z := by simp [Q,Matrix.det_fin_two]

theorem vecMul_Q (z a b : E) : Matrix.vecMul ![a,b] (Q z) = row z a b := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp [Matrix.vecMul_apply,dotProduct,Fin.sum_univ_two,Q,row]

theorem coordinates_row {z : E} (hz : z⁻¹-z ≠ 0) (a b : E) :
    coordinates z (row z a b) = ![a,b] := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp only [coordinates,row,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      div_eq_iff hz] <;> ring

theorem row_coordinates {z : E} (hz : z⁻¹-z ≠ 0) (x : Fin 2 → E) :
    row z (coordinates z x 0) (coordinates z x 1) = x := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp only [coordinates,row,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  · rw [← add_div,div_eq_iff hz]
    ring
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hz]
  ring

theorem coordinates_scale (z c : E) (x : Fin 2 → E) :
    coordinates z (fun i => c*x i) = fun i => c*coordinates z x i := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [coordinates] <;> ring

variable [NumberField E]

theorem sup_two (v : FinPlace E) (x : Fin 2 → E) :
    v.place.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  apply le_antisymm
  · refine v.place.abvMax_le (le_max_of_le_left (v.abv.nonneg _)) ?_
    intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · apply le_max_left
    · apply le_max_right
  · exact max_le (v.place.le_abvMax (Set.finite_range _) 0)
      (v.place.le_abvMax (Set.finite_range _) 1)

theorem sup_row_le (v : FinPlace E) {z : E} (hz : v.abv z = 1) (a b : E) :
    v.place.abvMax (row z a b) ≤ max (v.abv a) (v.abv b) := by
  rw [sup_two]
  refine max_le (v.isNonarchimedean a b) ?_
  have h := v.isNonarchimedean (a*z) (b*z⁻¹)
  rw [map_mul,map_mul,map_inv₀ v.abv,hz,inv_one,mul_one,mul_one] at h
  exact h

theorem sup_coordinates_le (v : FinPlace E) {z : E} (hz : v.abv z = 1)
    (hd : v.abv (z⁻¹-z) = 1) (x : Fin 2 → E) :
    max (v.abv (coordinates z x 0)) (v.abv (coordinates z x 1)) ≤ v.place.abvMax x := by
  rw [sup_two]
  simp only [coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    map_div₀ v.abv,hd,div_one]
  apply max_le
  · have h := v.isNonarchimedean (x 0*z⁻¹) (-(x 1))
    rw [← sub_eq_add_neg,map_mul,map_inv₀ v.abv,hz,inv_one,mul_one,
      AbsoluteValue.map_neg] at h
    exact h
  · have h := v.isNonarchimedean (x 1) (-(x 0*z))
    rw [← sub_eq_add_neg,AbsoluteValue.map_neg,map_mul,hz,mul_one,max_comm] at h
    exact h

theorem sup_row (v : FinPlace E) {z : E} (hz : v.abv z = 1)
    (hd : v.abv (z⁻¹-z) = 1) (a b : E) :
    v.place.abvMax (row z a b) = max (v.abv a) (v.abv b) := by
  refine (sup_row_le v hz _ _).antisymm ?_
  have hn : z⁻¹-z ≠ 0 := by intro h; simp [h] at hd
  simpa [coordinates_row hn] using (sup_coordinates_le v hz hd (row z a b))

end Selected

namespace Radicals
open Selected
variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)

theorem finite_det (v : FinPlace E) : v.abv (r.z⁻¹-r.z) = 1 := by
  apply (pow_left_inj₀ (v.abv.nonneg _) zero_le_one (by decide : 2 ≠ 0)).mp
  rw [← map_pow,r.determinant_unit,AbsoluteValue.map_neg,map_one,one_pow]

theorem finite_row (v : FinPlace E) {s : Size} {x : Slot} (hx : x ∈ s.slots) (a b : E) :
    v.place.abvMax (row (r.z^x.k) a b) = max (v.abv a) (v.abv b) := by
  apply sup_row
  · rw [map_pow,unit_abv r.prim.pow_eq_one,one_pow]
  · rw [r.slot_det hx,r.finite_det]

theorem finite_flag (v : FinPlace E) {w : E} (hw : w^12 = 1) :
    v.place.abvMax (flag r.z w) = 1 := by
  rw [flag,sup_row v (unit_abv r.prim.pow_eq_one v.abv) (r.finite_det v),
    unit_abv hw,map_one,max_self]

end Radicals
#print axioms Radicals.finite_flag
end ErdosWoods.Comparison.Orders
