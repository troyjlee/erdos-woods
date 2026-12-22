import SelectedNullSplit
import SelectedNullTransfer

/-!
# Uniform scalar error budget at a given degree of truncation
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open Filter

namespace Settings
variable [IsGalois ℚ E]

def SplittingAt (B : Null.Book A.Label) (C n K k D H N : ℕ) (ε : ℝ) : Prop :=
  ∀ (F : Layout s), Null.Outer F D H N →
    ∀ (m : ℕ), K ≤ m → ∀ (d Z : ℕ), m ≤ Z → Z ≤ m*C →
    2*Z ≤ K*d → K*d ≤ 2*Z+K → (∃ l : ℕ, Z = (2^k-1) * 2^l) →
    ∀ (V : Settings A t m K d Z C), V.B = B →
    ∀ (S : Finset ℕ), Trace.Covers S H N →
    ∀ (Q : ∀ v : FinPlace E, Prism v.resPrime E), (∀ v, Homogeneous (Q v)) →
    ∀ {cuts : FinPlace E → Finset ℝ}
      (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)),
      (∀ v, F.panelCuts v.resPrime ⊆ cuts v) →
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Nonempty (V.Split r F S Q Y a b) ∧
      (Design.count (Class E s) n K:ℝ) * (a+b) ≤ (m:ℝ)^2 * ε

def Splitting (B : Null.Book A.Label) (C n D H : ℕ) (ε : ℝ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ k : ℕ, 1 ≤ k ∧
    ∀ᶠ N : ℕ in atTop, SplittingAt r A t B C n K k D H N ε

end Settings
end ErdosWoods.Comparison.Orders.Radicals
