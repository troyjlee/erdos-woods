import SpectralSplitTarget
import SelectedNullLedger
import SelectedNullHomothety

/-!
# Reading the null-catalogue ledger from the spectral energy
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Null

def stamp (B : Book A.Label) (i : B.Label) (x : Board E F) :=
  (B.tile i).bitAt (r.shade x.1) (freq F x)

def unitCost (u : Board E F → ℕ) :=
  (frequencyProfile F S Q Y u).energy (localDifferent E S)

theorem price_ledger {D H N : ℕ} {δ : ℝ} {B : Book A.Label}
    (o : Outer F D H N) (hN : 0 < N) (hL : 2 * A.domain.hi ≤ H)
    (he : 0 < δ) (hp : r.SmallAt B D H N s δ) (ht : r.MixedAt B D H N s δ)
    (hs : Trace.Covers S H N) (hh : ∀ v, Homogeneous (Q v))
    (hy : ∀ v, F.panelCuts v.resPrime ⊆ cuts v) :
    Ledger (unitCost F S Q Y) (stamp r F B) (r.pointsAt A F).core (cushion E D H) δ := by
  have h₀ : A.domain.hi ≤ H := by linarith [Nat.cast_nonneg (α:=ℝ) H]
  have h₁ : 2 * A.domain.hi ≤ (↑(H*N:ℕ):ℝ) := hL.trans (by
    exact_mod_cast Nat.le_mul_of_pos_right H hN)
  have hz (e : Board E F → ℕ) (ha : ∀ x ∉ (r.pointsAt A F).core, e x = 0) :
      TestCore F (Function.curry e) A.domain.hi := fun i hi g => ha (g,i) (not_lt_of_ge hi)
  refine ⟨cushion_pos ..,he.le,fun i x => Tile.bitAt_le ..,?_,?_,?_,?_⟩
  · intro z c
    exact scale_energy F S Q Y (Function.curry z) c
  · intro e h n hn
    exact core_price F S Q Y (Function.curry e) o (hz e h) h₀ (fun g i => hn (g,i))
  · intro M a ha
    exact hp F o S hs Q hh Y hy M a ha
  · intro M a ha e h n hn
    exact ht F o S hs Q hh Y hy M a ha (Function.curry e) _ (hz e h) h₁ n
      (fun g i => hn (g,i))

#print axioms price_ledger
end Settings
end ErdosWoods.Comparison.Orders.Radicals
