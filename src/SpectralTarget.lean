import SpectralColumns

/-!
# The remaining spectral statement for length four

The statement quantifies only over the splitting fields, marks, flags
and four order functions needed for these six ratios. It asks for layer
readings satisfying the lower bounds of sections 12–16 and the global
upper bound of section 9 for the same readings. Stability is available
unconditionally. The implications below do not assume that every
function satisfying the local lower bounds obeys the global upper bound.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral Selected
open scoped Classical

/-- The local obligations on an integral reading, in the field
attached to one reduced cross ratio. -/
def LocalReadings (s : Size) (y : ℕ) (j : Row)
    (L : FinPlace (FieldOf y j) → Reading) : Prop :=
  ∀ v ∈ points (FieldOf y j) (Prices.primes s y),
    (L v).Valid s v.resPrime.val j ((Row.ratio y j).exponents v.resPrime.val)

/-- Specialization of the spectral comparison with the required local
estimates. There is no numerical search or stability premise left over
when applying this statement. -/
def SpectralHeight : Prop :=
  ∀ (s : Size) (y : ℕ) (hy : Row.Ready y s.cut) (j : Row),
    letI : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
    let r := radicals hy.positive j
    let A := Prices.primes s y
    r.Stable (r.selectedFlags A) (r.selectedMarks s) →
      ∃ L : FinPlace (FieldOf y j) → Reading, LocalReadings s y j L ∧ r.EquationFour s A L

/-- A sufficient formulation via actual window tests of arbitrarily
small normalized error. Tests can depend on ε, the readings cannot. -/
def SpectralTests : Prop :=
  ∀ (s : Size) (y : ℕ) (hy : Row.Ready y s.cut) (j : Row),
    letI : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
    let r := radicals hy.positive j
    let A := Prices.primes s y
    r.Stable (r.selectedFlags A) (r.selectedMarks s) →
      ∃ L : FinPlace (FieldOf y j) → Reading, LocalReadings s y j L ∧
        ∀ ε : ℝ, 0 < ε → Nonempty (Approximation (r.columns s A L) ε)

theorem SpectralTests.height (tests : SpectralTests) : SpectralHeight := by
  intro s y hy j
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  dsimp only
  intro stable
  obtain ⟨L,localBound,compare⟩ := tests s y hy j stable
  exact ⟨L,localBound,(radicals hy.positive j).from_approximations (Prices.covers s y) compare⟩

theorem SpectralHeight.rows (heightBound : SpectralHeight) : AllRows := by
  intro s y hy j
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  let r := radicals hy.positive j
  obtain ⟨L,localBound,upper⟩ := heightBound s y hy j
    (r.row_stable hy (Prices.subset s y) (Prices.prime s y))
  exact r.row_estimate hy (Prices.subset s y) (Prices.prime s y) upper localBound

#print axioms SpectralTests.height
#print axioms SpectralHeight.rows
end ErdosWoods.Comparison.Orders
