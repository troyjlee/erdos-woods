import SelectedScale

/-!
# Base change for the split height

An embedding of number fields preserves the split height when applied
both to the row and the frame. Inverting the parameter interchanges the
two split coordinates, which does not affect the height.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Selected
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith

variable {K E : Type*} [Field K] [Field E]

theorem coordinates_inv (z : K) (x : Fin 2 → K) :
    coordinates z⁻¹ x = ![coordinates z x 1, coordinates z x 0] := by
  funext j
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
    simp only [coordinates,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,inv_inv]
  · rw [← neg_sub (x 1),← neg_sub z⁻¹,neg_div_neg_eq]
  rw [← neg_sub (x 0 * z⁻¹),← neg_sub z⁻¹,neg_div_neg_eq]

theorem coordinates_map (f : K →+* E) (z : K) (x : Fin 2 → K) :
    coordinates (f z) (f ∘ x) = f ∘ coordinates z x := by
  funext j
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> simp [coordinates]

variable [NumberField K] [NumberField E]

def localLog (z : K) (x : Fin 2 → K) : Place K → ℝ
  | .inf v => archLog z v x
  | .fin v => finiteLog v x

theorem local_support (z : K) (x : Fin 2 → K) :
    Function.HasFiniteSupport (localLog z x) := by
  apply ((Place.finite_base K none).union ((finiteSupport x).image Place.fin)).subset
  intro v hv
  cases v with
  | inf v => exact Or.inl rfl
  | fin v => exact Or.inr ⟨v,hv,rfl⟩

theorem height_sum (z : K) (x : Fin 2 → K) :
    height z x = ∑ᶠ v : Place K, v.weight * localLog z x v := by
  have h : Function.HasFiniteSupport (fun v : Place K => v.weight * localLog z x v) :=
    (local_support z x).mul_right Place.weight
  rw [height,add_comm,Place.finsum_split h]
  rfl

theorem local_comap (f : K →+* E) (z : K) (x : Fin 2 → K) (w : Place E) :
    localLog (f z) (f ∘ x) w = localLog z x (w.comap f) := by
  cases w with
  | fin v =>
    simp only [Place.comap_fin,localLog,finiteLog,sup_two,FinPlace.abv_comap,
      Function.comp_apply]
  | inf v =>
    rw [Place.comap_inf,localLog,localLog,archLog,archLog,coordinates_map]
    rfl

theorem height_map (f : K →+* E) (z : K) (x : Fin 2 → K) :
    height (f z) (f ∘ x) = height z x := by
  rw [height_sum,height_sum,← Place.weighted_comap f (local_support z x)]
  exact finsum_congr fun w => congrArg (w.weight * ·) (local_comap f z x w)

theorem height_inv (z : K) (x : Fin 2 → K) : height z⁻¹ x = height z x := by
  unfold height archHeight
  congr 1
  refine sum_congr rfl fun v _ => ?_
  simp only [archLog,coordinates_inv,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,add_comm]

#print axioms height_map
#print axioms height_inv
end ErdosWoods.Comparison.Orders.Selected
