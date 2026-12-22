import SpectralFiniteSort

/-!
# Two moments and the square cost under scalar sorting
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



variable (q z : Board E A → ℕ)

theorem square_sort :
    (frequencyProfile A S Q Y (floorPair A q z)).square +
        (frequencyProfile A S Q Y (ceilPair A q z)).square =
      (frequencyProfile A S Q Y q).square + (frequencyProfile A S Q Y z).square := by
  simp only [frequencyProfile,boardSquare,Layout.average,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro i _
  change (↑(min (q (g,i)) (z (g,i))):ℝ)^2 * _ + (↑(max (q (g,i)) (z (g,i))):ℝ)^2 * _ = _
  rcases le_total (q (g,i)) (z (g,i)) with h|h
  · rw [min_eq_left h,max_eq_right h]
    rfl
  · rw [min_eq_right h,max_eq_left h,add_comm]
    rfl

def massAxis (z : Board E A → ℕ) := boardMass A (Function.curry z)
def lengthAxis (z : Board E A → ℕ) := boardLength A (Function.curry z)

omit [IsGalois ℚ E] in
theorem massAxis_add :
    massAxis A (q+z) = massAxis A q + massAxis A z := by
  simp only [massAxis,boardMass,Layout.average,Function.curry,Pi.add_apply,Nat.cast_add,
    add_mul,sum_add_distrib]

omit [IsGalois ℚ E] in
theorem lengthAxis_add :
    lengthAxis A (q+z) = lengthAxis A q + lengthAxis A z := by
  simp only [lengthAxis,boardLength,Layout.logarithmic,Function.curry,Pi.add_apply,Nat.cast_add,
    add_mul,sum_add_distrib]

def polePair (a b : Board E A → ℕ) :=
  lengthAxis A a * massAxis A b / Fintype.card Gal(E/ℚ)

omit [IsGalois ℚ E] in
theorem pole_four (w a b : Board E A → ℕ) :
    polePair A w w + polePair A (w+a+b) (w+a+b) =
    polePair A (w+a) (w+a) + polePair A (w+b) (w+b) + polePair A a b + polePair A b a := by
  simp only [polePair,lengthAxis_add,massAxis_add]
  ring

theorem product_sort :
    (frequencyProfile A S Q Y (floorPair A q z)).product +
        (frequencyProfile A S Q Y (ceilPair A q z)).product =
      (frequencyProfile A S Q Y q).product + (frequencyProfile A S Q Y z).product +
        polePair A (excessPair A q z) (excessPair A z q) +
        polePair A (excessPair A z q) (excessPair A q z) := by
  have h := pole_four A (floorPair A q z) (excessPair A q z) (excessPair A z q)
  rw [floor_add_both,floor_add_excess,floor_add_other] at h
  exact h

#print axioms product_sort
end ErdosWoods.Comparison.Orders.Radicals
