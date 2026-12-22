import SpectralLimit
import SelectedNullBudget

/-!
# The scalar bounds and the remaining price comparison
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Selected ErdosWoods.Comparison.Four.Spectral

def RowTransfer : Prop :=
  ∀ (s : Size) (y : ℕ) (hy : Row.Ready y s.cut) (j : Row),
    letI : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
    (radicals hy.positive j).Transfer s

def RowScalarBounds : Prop :=
  ∀ (s : Size) (y : ℕ) (hy : Row.Ready y s.cut) (j : Row),
    letI : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
    (radicals hy.positive j).ScalarBounds s

theorem Radicals.scalarBounds {y : ℕ} {j : Row}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (r : Radicals (Row.ratio y j).value E) (s : Size) : r.ScalarBounds s := by
  intro A t B C n D H _ _ _ he _ _ _ _ _ _ _ _ hL p
  exact Radicals.Settings.split_budget r C n t p hL he

theorem rowScalarBounds : RowScalarBounds := by
  intro s y hy j
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  exact (radicals hy.positive j).scalarBounds s

theorem RowTransfer.benchmark (h : RowTransfer) : BenchmarkBound := by
  intro s y hy j
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  dsimp only
  intro _
  exact (radicals hy.positive j).equation_of_transfer hy (rowScalarBounds s y hy j) (h s y hy j)

theorem RowTransfer.height (h : RowTransfer) : SpectralHeight :=
  h.benchmark.height

#print axioms rowScalarBounds
#print axioms RowTransfer.height
end ErdosWoods.Comparison.Orders
