import OrdersRunEffect

/-!
# Period tests for the steps of a schedule

All nominal cells have a leaf, Galois label and integer frequency rank.
The enlarged physical markers use the leaf scaling of the binary tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

variable {v : FinPlace K} {D : ℕ} {s : Shape}
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

variable {χ : Type} {ε δ : ℝ}

open Finset
namespace Schedule
variable {P Q : Operation K D s χ} {L R : Steps K D s χ}

structure Cells (K : Type) [Field K] [NumberField K] (s : Shape) (χ : Type) where
  leaf : χ → s.Leaf
  label : χ → Gal(K/ℚ)
  pos : χ → ℕ
  band : χ → Band

namespace Cells
open Tiling
variable (S : Cells K s χ) (t : χ → ℝ)

def physical (he : 0 ≤ ε) (x : χ) :=
  Circuit.markerBand ((S.band x).scale (exp (t x)) (exp_pos _)) (S.leaf x) he

theorem physical_len (he : 0 ≤ ε) (x : χ) :
    (S.physical t he x).len = (S.band x).len + 2*ε := by
  rw [physical,Circuit.marker_len,Band.len_scale]

def amount (M : Finset χ) := ∑ x ∈ M, (S.band x).len

def before (P Q : Operation K D s χ) :=
  ∀ x ∈ P.cells, ∀ y ∈ Q.cells, S.pos y < S.pos x

def Covers (he : 0 ≤ ε) (P : Operation K D s χ) :=
  ∀ j τ, τ ∈ (P.reg j).labels → ∀ F : Finset Band,
    (∀ x ∈ P.cells, S.leaf x = j → S.label x = τ → S.physical t he x ∈ F) →
    Profile.Covers (Fintype.card (Res P.place)) (Digits.bands F)

def Paid (P : Operation K D s χ) := S.amount P.cells ≤ ∑ j, P.length j

theorem obtain_cover {t : χ → ℝ} {S : Cells K s χ} {he : 0 ≤ ε}
    (h : S.Covers t he P) {j τ} (ha : τ ∈ (P.reg j).labels) :
    ∃ F : Finset Band, Profile.Covers (Fintype.card (Res P.place)) (Digits.bands F) ∧
      ∀ B ∈ F, ∃ x ∈ P.cells, S.leaf x = j ∧ S.label x = τ ∧ S.physical t he x = B := by
  let F := (P.cells.filter (fun x => S.leaf x = j ∧ S.label x = τ)).image (S.physical t he)
  refine ⟨F,h _ _ ha F (fun x hx hj ht => mem_image.mpr ⟨x,mem_filter.mpr
    ⟨hx,hj,ht⟩,rfl⟩),?_⟩
  intro B hB
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  exact ⟨x,hx,h₁,h₂,rfl⟩

/-- Each single-site visit supplies its entire residue period. -/
theorem covers_insert (he : 0 ≤ ε) (R : Sites K p ι) (hp : p.Coprime D) (j : s.Leaf)
    (cell : ι → χ) (A : Finset ι) (i : ι)
    (hj : S.leaf (cell i) = j) (hg : S.label (cell i) = R.label i)
    (hb : R.length i ≤ (S.band (cell i)).len) :
    S.Covers t he (R.insertStep β hp j cell A i) := by
  intro l τ ht F hF
  by_cases h : l = j
  · subst l
    simp only [Sites.insertStep,↓reduceIte,Sites.entry,mem_singleton] at ht
    subst τ
    have hq : 1 < (Fintype.card (Res (R.place i)) : ℝ) := by
      exact_mod_cast Fintype.one_lt_card
    exact (whole (t:=t (cell i)) hq
      (show 0 < s.share (S.leaf (cell i)) by unfold Shape.share; positivity) he hb).mono
      (fun _ hz => ⟨_,hF (cell i) (mem_singleton_self _) hj hg,hz⟩)
  simp [Sites.insertStep,h,Register.idle] at ht

theorem paid_insert (R : Sites K p ι) (hp : p.Coprime D) (j : s.Leaf)
    (cell : ι → χ) (A : Finset ι) (i : ι)
    (hb : (S.band (cell i)).len ≤ R.length i) :
    S.Paid (R.insertStep β hp j cell A i) := by
  refine le_trans ?_ (single_le_sum (f:=fun r => (R.insertStep β hp j cell A i).length r)
    (fun l _ => (Register.length_nonneg _)) (mem_univ j))
  simpa [amount,Operation.length,Sites.insertStep,R.entry_length] using hb

#print axioms covers_insert
#print axioms paid_insert
end Cells
end Schedule
end ErdosWoods.Comparison.Orders.Tree
