import SpectralStageBudget

/-!
# Choosing a decreasing sequence of stage depths with room for all preceding taps
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Filter
open scoped Classical
variable {β : Type} [LinearOrder β] {W : ℝ} {t : β → ℝ}

structure Depths (W : ℝ) (t : β → ℝ) : Prop where
  floor : ∀ i, W ≤ t i
  gap : ∀ i j, i < j → W * (1+t j) + W ≤ t i

theorem Depths.choose [Fintype β] (W : ℝ) : ∃ t : β → ℝ, Depths W t := by
  have h (s : Finset β) : ∃ t : β → ℝ, (∀ i ∈ s, W ≤ t i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → W * (1+t j) + W ≤ t i := by
    induction s using Finset.induction_on_min with
    | empty => exact ⟨fun _ => W,by simp,by simp⟩
    | insert a s ha ih =>
      obtain ⟨u,hu,hg⟩ := ih
      obtain ⟨z,hz⟩ := Finite.bddAbove_range (fun i => W * (1+u i) + W)
      refine ⟨fun i => if i = a then max z W else u i,?_,?_⟩
      · intro i hi
        dsimp only
        split
        · exact le_max_right _ _
        next h => exact hu i ((mem_insert.mp hi).resolve_left h)
      intro i hi j hj hij
      have hne : j ≠ a := by
        rintro rfl
        rcases mem_insert.mp hi with he|he
        · exact hij.ne he
        exact hij.not_gt (ha _ he)
      dsimp only
      rw [ite_eq_right hne]
      split
      · exact le_trans (hz (Set.mem_range_self j)) (le_max_left _ _)
      next h =>
        exact hg i ((mem_insert.mp hi).resolve_left h) j ((mem_insert.mp hj).resolve_left hne) hij
  obtain ⟨u,hu,hg⟩ := h univ
  exact ⟨u,fun i => hu i (mem_univ _),fun i j => hg i (mem_univ _) j (mem_univ _)⟩

theorem Depths.separated (h : Depths W t) (hw : 1 ≤ W) {i j : β} (hij : i < j) :
    t j + W ≤ t i := by
  have hj := hw.trans (h.floor j)
  have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1+t j by linarith)
  linarith only [h₁,h.gap i j hij]

theorem Depths.antitone (h : Depths W t) (hw : 1 ≤ W) : Antitone t := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (le_add_of_nonneg_right (zero_le_one.trans hw)).trans (h.separated hw hl)

#print axioms Depths.choose

end ErdosWoods.Comparison.Orders.Filtration
