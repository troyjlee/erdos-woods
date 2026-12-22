import SelectedNullHomothety
import SpectralPrepared

/-!
# The finite contact cannot decrease on sorting two scalar orders
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Filtration
variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))



open ErdosWoods.Comparison.Orders.Symmetric (cross_comm)
variable (v : FinPlace E) (P : Prism v.resPrime E)

theorem interaction_four (z a b : Weight A E) (u : ℝ) :
    interaction P (enumerate v A (z+a) u) + interaction P (enumerate v A (z+b) u) ≤
      interaction P (enumerate v A z u) + interaction P (enumerate v A (z+a+b) u) := by
  have ha := interaction_diff A v P (z+a) b u
  have hb := interaction_diff A v P z b u
  have ht : cross P (enumerate v A b u) (enumerate v A z u) ≤
      cross P (enumerate v A b u) (enumerate v A (z+a) u) := by
    rw [cross_comm,cross_comm P (enumerate v A b u)]
    unfold cross
    rw [((enumerate_sum_perm A v z a u).map _).sum_eq,List.map_append,List.sum_append]
    refine le_add_of_nonneg_right (List.sum_nonneg (fun x hx => ?_))
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact P.w_nonneg ..
  unfold delta at ha hb
  linarith only [ha,hb,ht]

theorem finite_four (z a b : Weight A E) :
    finitePair A S Q Y (z+a) + finitePair A S Q Y (z+b) ≤
      finitePair A S Q Y z + finitePair A S Q Y (z+a+b) := by
  unfold finitePair Haar.Division.estimate
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  apply sum_le_sum
  intro i _
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (interaction_four A v (Q v) z a b _) i.width_pos.le

variable (q r' : Board E A → ℕ)
def floorPair := fun x => min (q x) (r' x)
def ceilPair := fun x => max (q x) (r' x)
def excessPair := fun x => q x - r' x

omit [IsGalois ℚ E] in
theorem floor_add_excess : floorPair A q r' + excessPair A q r' = q := by
  ext x; simp only [floorPair,excessPair,Pi.add_apply];omega

omit [IsGalois ℚ E] in
theorem floor_add_other : floorPair A q r' + excessPair A r' q = r' := by
  ext x; simp only [floorPair,excessPair,Pi.add_apply];omega

omit [IsGalois ℚ E] in
theorem floor_add_both :
    floorPair A q r' + excessPair A q r' + excessPair A r' q = ceilPair A q r' := by
  ext x; simp only [floorPair,ceilPair,excessPair,Pi.add_apply];omega

theorem finite_sort :
    (frequencyProfile A S Q Y q).contact + (frequencyProfile A S Q Y r').contact ≤
    (frequencyProfile A S Q Y (floorPair A q r')).contact +
      (frequencyProfile A S Q Y (ceilPair A q r')).contact := by
  have h := finite_four A S Q Y (Function.curry (floorPair A q r'))
    (Function.curry (excessPair A q r')) (Function.curry (excessPair A r' q))
  have he (x y : Board E A → ℕ) :
      Function.curry x + Function.curry y = Function.curry (x+y) := rfl
  rw [he,he,he,floor_add_both,floor_add_excess,floor_add_other] at h
  exact h

#print axioms finite_sort
end ErdosWoods.Comparison.Orders.Radicals
