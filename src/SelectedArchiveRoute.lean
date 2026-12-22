import SelectedArchiveMast
import SelectedArchiveBroadcast

/-! # The active slot on a panel is covered by its corresponding marker -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Archive
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Discount
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) (Q : Prism v.resPrime E)
    {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
    {γ : Type} (w : Board E A → γ → ℕ) {B : Band}
    {g : Gal(E/ℚ)} {i : ℕ} {I : A.Piece} {z : Slot v.resPrime E}

theorem enclosed : (channels v A Q Y w).Enclosed (slots v A) := by
  intro B _ j z h
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  obtain ⟨I,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  change z ∈ slots v A B
  rw [(List.mem_replicate.mp h).2]
  exact here v A (mem_toList.mp hi)

theorem depth (hB : B ∈ Y.parts) {j : γ}
    (hz : z ∈ (channels v A Q Y w).index B j) :
    (channels v A Q Y w).depth B j z =
      w (cell v A B z (enclosed v A Q Y w B hB j z hz)) j := by
  rw [← (channels v A Q Y w).at_slot hB (i := j) hz]
  exact congrFun (cell_order v A Q Y w hB (enclosed v A Q Y w B hB j z hz)) j

theorem covers {H : ℕ} {b : Budget v.resPrime}
    (hw : ∀ x j, w x j ≤ H) (hs : A.last ≤ b.shifts) (hn : 2*H ≤ b.n) :
    (channels v A Q Y w).Covers b := by
  intro B hB j z hz
  refine ⟨(short v A (enclosed v A Q Y w B hB j z hz)).le.trans hs,?_⟩
  rw [depth v A Q Y w hB hz]
  exact (Nat.mul_le_mul_left _ (hw ..)).trans hn

open Cone WindowPrice Tree.Polar
open Filtration (Column)

variable {β α m X Z : Type} [Fintype α] [Fintype m] [Fintype β] [Fintype γ] {κ : ℝ}
    [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    {env : Env X} {aux : Env Z} {N : β → ℕ}
    (M : Machine E (env.prod aux) (α × m) γ N) (L : γ → Column N → 𝓞 E) (hk : 0 < κ)

theorem released (sub : A.panelCuts v.resPrime ⊆ C)
    (h : ∀ x : Board E A, ∀ j i, M.original L j i ∈
      deliveries (revenue M) M.cut.J κ x.1⁻¹ (x.2.val.scale κ hk) (w x i) M.prefixDepth) :
    Released M L (channels v A Q Y w) hk := by
  intro B hB j z hz
  rw [depth v A Q Y w hB hz]
  have hm := enclosed v A Q Y w B hB j z hz
  obtain ⟨g,I,i,hi,rfl⟩ := find v A hm
  erw [cell_here v A (g:=g) hi]
  refine ⟨g⁻¹,I.val,rfl,?_,fun a => h (g,I) a j⟩
  intro u hu
  have he := A.hits_const (Y.clean B hB) sub (Haar.sample_mem _) hu I
  exact (mem_filter.mp (show i ∈ A.hits v.resPrime u I from he ▸ hi)).2

#print axioms released
end ErdosWoods.Comparison.Orders.Radicals.Archive
