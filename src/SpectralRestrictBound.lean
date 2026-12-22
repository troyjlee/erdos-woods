import SpectralSelectedCost

/-!
# Restriction to faces with smaller logarithmic bounds
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

namespace SelectedCost
variable {v τ : ℝ}

def restrictBound (C : SelectedCost M A P symbol penalty H B v τ) {b : ℝ} (hb : b ≤ B) :
    SelectedCost M A P symbol penalty H b v τ where
  value := C.value
  bound := by
    intro R _ _ r hr F
    let F' : Face M A P (symbol ∘ r) (penalty ∘ r) H B :=
      { F with bounded := fun i σ => (F.bounded i σ).trans hb }
    exact C.bound r hr F'
  shift := C.shift

#print axioms restrictBound

end SelectedCost
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
