import SelectedArchiveHorizon

/-! # Identify a panel slot with its unique physical interval and automorphism -/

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

def cell (B : Band) (z : Slot v.resPrime E) (hz : z ∈ slots v A B) : Board E A :=
  ((find v A hz).choose,(find v A hz).choose_spec.choose)

theorem cell_used (hz : z ∈ slots v A B) :
    z.1 ∈ A.hits v.resPrime (Haar.sample B) (cell v A B z hz).2 ∧
      z = location v z.1 (cell v A B z hz).1 := by
  obtain ⟨i,h,e⟩ := (find v A hz).choose_spec.choose_spec
  have he : z.1 = i := congrArg Prod.fst e
  rw [he]
  exact ⟨h,e⟩

theorem cell_here (hi : i ∈ A.hits v.resPrime (Haar.sample B) I)
    (hz : location v i g ∈ slots v A B) :
    cell v A B (location v i g) hz = (g,I) := by
  obtain ⟨h,e⟩ := cell_used v A hz
  exact Prod.ext (location_inj v e).2.symm (A.unique h hi)

theorem cell_order (hB : B ∈ Y.parts)
    (hz : z ∈ slots v A B) :
    (channels v A Q Y w).orderAt B z = w (cell v A B z hz) := by
  obtain ⟨hi,e⟩ := cell_used v A hz
  exact (congrArg ((channels v A Q Y w).orderAt B) e).trans (order v A Q Y w hB hi)

theorem counted (hz : z ∈ slots v A B) :
    (enumerate v A (fun _ _ => 1) (Haar.sample B)).count z = 1 := by
  obtain ⟨g,I,i,hi,rfl⟩ := find v A hz
  exact enumerate_at v A g _ hi

theorem sum_slots (B : Band) (f : Slot v.resPrime E → ℝ) :
    ∑ z ∈ slots v A B, f z =
      ∑ g, ∑ I : A.Piece, ∑ i ∈ A.hits v.resPrime (Haar.sample B) I,
        f (location v i g) := by
  have h := enumerate_sum v A (fun _ _ => 1) (Haar.sample B) f
  simp only [Nat.cast_one,one_mul] at h
  rw [←h,sum_list_map_count]
  refine sum_congr rfl fun i hi => ?_
  rw [←one_nsmul (f i)]
  have he : (enumerate v A (fun _ _ => 1) (Haar.sample B)).count i = 1 := counted v A hi
  simp only [smul_smul,mul_one]
  congr 1
  exact he.symm.trans <| List.countP_congr (fun _ _ => by simp only [beq_iff_eq])

#print axioms sum_slots
end ErdosWoods.Comparison.Orders.Radicals.Archive
