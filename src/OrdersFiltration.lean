import OrdersPower
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
# Row data for one slot of a packet presentation

Blocks are ordered by their position in the row filtration. Block h
uses N h + 1 coordinates, so N h = 0 represents a scalar. The levels
are indexed starting at one. The lifts can differ from slot to slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical
variable {R : Type*} [CommRing R] {β γ : Type} [Fintype γ] [LinearOrder β]
variable {N : β → ℕ}

abbrev Column (N : β → ℕ) := (h : β) × Rows (N h)

abbrev Active {ι : Type} (q : ι → ℕ) (j : ℕ) := {i // j ≤ q i}

/-- A square change of basis on just the active rows. -/
structure Change {ι σ : Type} (L : γ → ι → R) (q : γ → ℕ) (o : σ → ℕ)
    (U : σ → ι → R) (j : ℕ) where
  e : Active q j ≃ Active o j
  C : Matrix (Active q j) (Active q j) R
  ne : C.det ≠ 0
  row : ∀ (i : Active q j) (a : ι),
    U (e i).val a = ∑ l : Active q j, C i l * L l.val a

/-- Row lifts for a single slot. With field coefficients use d = 1.
When clearing denominators, multiply every U and every C by d. -/
structure Lift [Fintype β] (L : γ → Column N → R)
    (q : γ → ℕ) (o : Column N → ℕ) (M : β → Pairing R) (d : R) where
  nonzero : d ≠ 0
  U : Column N → Column N → R
  later : ∀ a, 0 < o a → ∀ b, a.1 < b.1 → U a b = 0
  leading : ∀ (h : β) (i : Rows (N h)), 0 < o ⟨h,i⟩ → ∀ k,
    U ⟨h,i⟩ ⟨h,k⟩ = d * rho (N h) (M h) i k
  layer : ∀ j : ℕ, 0 < j → Change L q o U j

end ErdosWoods.Comparison.Orders.Filtration
