import SpectralPrices
import OrdersReplay

/-!
# Reading equation (4) in the independent-orders normalization

Use the two actual mark columns, the field's finite places and the
root selected at each flag. The only variable local data in this
formula are the layer readings. Their values must arise from the same
test as the one used in the absolute comparison.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral Selected
open scoped Classical
namespace Radicals

variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)

def columns (s : Size) (A : Finset ℕ) (L : FinPlace E → Reading) : Columns (FinPlace E) where
  places := points E A
  scale v := v.place.weight * log v.resPrime.val
  volume v := r.volumeLog s L v / log v.resPrime.val
  contact v := Prices.contact s v.resPrime.val
  different v _ := Local.delta v.resPrime.val
  flag v := (r.selectedFlags A).weight v / log v.resPrime.val
  flagHeight v := height r.z (flag r.z ((r.selectedFlags A).root v))
  square b := Finite.square s (power b)
  height := r.markHeight s
  arch b := Infinity.fee (column s (power b))

variable {s : Size} {A : Finset ℕ} {L : FinPlace E → Reading}

theorem column_arch (s : Size) (A : Finset ℕ) (L : FinPlace E → Reading) :
    (∑ b, (r.columns s A L).arch b) = Infinity.total s := by
  rw [Fintype.sum_bool,add_comm]
  rfl

theorem column_finite (L : FinPlace E → Reading) (h : Prices.Covers s A) :
    (r.columns s A L).totals.C = Finite.total s := by
  rw [← Prices.total h,← weight_sum E h.only]
  apply sum_congr rfl
  intro v _
  change v.place.weight * log v.resPrime.val * Prices.fee s v.resPrime.val =
    v.place.weight * (Prices.fee s v.resPrime.val * log v.resPrime.val)
  ring

theorem column_volume (s : Size) (A : Finset ℕ) (L : FinPlace E → Reading) :
    (r.columns s A L).totals.V - (r.columns s A L).totals.W =
      ∑ v ∈ points E A, v.place.weight * (r.volumeLog s L v - r.flagLog A v) := by
  unfold Columns.totals
  simp only
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  have pos : 0 < log v.resPrime.val :=
    log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  simp only [columns,flagLog]
  field_simp

theorem equation_iff (L : FinPlace E → Reading) (h : Prices.Covers s A) :
    (r.columns s A L).totals.Bound ↔ r.EquationFour s A L := by
  have hA : (r.columns s A L).totals.A = Infinity.total s := r.column_arch _ _ _
  have hH : (r.columns s A L).totals.H = ∑ b, r.markHeight s b := rfl
  rw [Totals.Bound,EquationFour,← r.column_volume,r.column_finite L h,hH,hA]
  constructor <;> intro b <;> linarith only [b]

theorem from_absolute [IsGalois ℚ E] (h : Prices.Covers s A)
    (a : Absolute (FinPlace E))
    (change : ∀ v ∈ points E A, a.Change (r.columns s A L) r.lifts v)
    (upper : a.Bound (r.columns s A L) r.lifts) :
    r.EquationFour s A L :=
  (r.equation_iff L h).mp (Absolute.descent change upper)

theorem from_approximations (h : Prices.Covers s A)
    (approx : ∀ ε : ℝ, 0 < ε → Nonempty (Approximation (r.columns s A L) ε)) :
    r.EquationFour s A L :=
  (r.equation_iff L h).mp (bound_of_approximations approx)

#print axioms equation_iff
#print axioms from_absolute
#print axioms from_approximations
end Radicals
end ErdosWoods.Comparison.Orders
