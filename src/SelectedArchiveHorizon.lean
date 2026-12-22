import SelectedArchiveBus
import SpectralChannels
import SpectralBoard

/-! # The canonical arithmetic slots and channels of a sampled panel -/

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

def slots (B : Band) : Finset (Slot v.resPrime E) :=
  (enumerate v A (fun _ _ => 1) (Haar.sample B)).toFinset

def panels : Jet.Panels (v := v) Q Band :=
  Y.testPanels (fun _ _ => 1) (by intros; simp) (fun _ => []) (fun _ => [])

def labels (B : Band) (j : γ) : List (Slot v.resPrime E) :=
  enumerate v A (fun g I => w (g,I) j) (Haar.sample B)

def channels : Jet.Channels (panels v Q Y) γ (Slot v.resPrime E) :=
  Jet.Channels.booked _ (labels v A w)

theorem here (hi : i ∈ A.hits v.resPrime (Haar.sample B) I) :
    location v i g ∈ slots v A B := by
  rw [slots,List.mem_toFinset,←List.count_pos_iff,enumerate_at v A g _ hi]
  exact Nat.one_pos

theorem find (hz : z ∈ slots v A B) :
    ∃ g I i, i ∈ A.hits v.resPrime (Haar.sample B) I ∧ z = location v i g := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
  obtain ⟨I,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  exact ⟨g,I,i,mem_toList.mp hi,(List.mem_replicate.mp h).2⟩

theorem short (hz : z ∈ slots v A B) : z.1 < A.last := by
  obtain ⟨g,I,i,hi,rfl⟩ := find v A hz
  exact mem_range.mp (mem_filter.mp hi).1

theorem order (hB : B ∈ Y.parts)
    (hi : i ∈ A.hits v.resPrime (Haar.sample B) I) :
    (channels v A Q Y w).orderAt B (location v i g) = w (g,I) := by
  funext j
  rw [channels,Jet.Channels.booked_at _ (show B ∈ (panels v Q Y).parts from hB)]
  exact enumerate_at v A g _ hi

#print axioms order
end ErdosWoods.Comparison.Orders.Radicals.Archive
