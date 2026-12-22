import SpectralDroppedColumn

/-!
# Match all residue readings at one auxiliary prime

Promote the unique vanishing diagonal coordinate to the top. Replacing
that diagonal entry by one permits full-rank elimination. Whenever the
original depth is too low, triangularity recovers the missing zero.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {M C : Matrix R R K} {v : X → K →+* ℂ} {t : ℝ} {w h : R → ℝ} {H : ℝ}

theorem residue_match (hh : Antitone h) (H : ℝ)
    {j : R} (hl : M.IsLowerTriangular) (hz : M j j = 0)
    (hd : ∀ k, k ≠ j → M k k ≠ 0) :
    ∃ (C : Matrix R R K) (f : R ≃ R),
      C.IsUpperTriangular ∧ (∀ i, C i i ≠ 0) ∧
      (∀ i k, h k < promote h H {j} (f i) → (C*M) i k = 0) ∧
      (H-h j)/2 ≤ ∑ i, gain h (promote h H {j}) f i := by
  let v : Empty → K →+* ℂ := Empty.elim
  obtain ⟨C,f,hC,_⟩ := match_depths (v:=v) (repair_det hl hd) (le_refl (0:ℝ))
    (fun x => x.elim) (promote h H {j})
  refine ⟨C,f,hC.first,hC.diag,?_,by simpa using gain_sum h H {j} f⟩
  intro i k hk
  have he (l : R) (hn : l ≠ j) (ht : h l < promote h H {j} (f i)) : (C*M) i l = 0 := by
    rw [←repair_mul hn]
    apply hC.high
    rwa [show promote h H {j} l = h l by simp [promote,hn]]
  by_cases hn : k = j
  · subst k
    exact dropped hl hz (fun l h' => hd l h'.ne') (fun l h' =>
      he l h'.ne' ((hh h'.le).trans_lt hk))
  exact he k hn hk

#print axioms residue_match

end ErdosWoods.Comparison.Orders.Metric
