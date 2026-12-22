import SpectralPivotAssignment

/-!
# Match arbitrary forward depths to distinct first indices in reverse order

Use the same elimination in an integral domain and in residue fields.
The bound is simultaneous over a prescribed family of complex evaluations.
An empty family suffices when working in a residue field.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {M C : Matrix R R K} {v : X → K →+* ℂ} {t : ℝ} {w h : R → ℝ} {H : ℝ}

def levelRank (w : R → ℝ) (i : R) := (univ.filter fun j => w j ≤ w i).card

omit [LinearOrder R] in
theorem rank_strict {i j : R} (h : w i < w j) : levelRank w i < levelRank w j := by
  have hs : (univ.filter fun k => w k ≤ w i) ⊆ (univ.filter fun k => w k ≤ w j) :=
    fun _ hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h.le⟩
  refine card_lt_card ((ssubset_iff_of_subset hs).mpr ?_)
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,
    fun he => h.not_ge (mem_filter.mp he).2⟩

structure Matched (M : Matrix R R K) (w : R → ℝ)
    (C : Matrix R R K) (f : R ≃ R) : Prop where
  first : C.IsUpperTriangular
  diag : ∀ i, C i i ≠ 0
  high : ∀ i j, w j < w (f i) → (C*M) i j = 0

theorem match_depths (hm : M.det ≠ 0) (ht : 0 ≤ t) (hs : smallAt v M (exp t)) (w : R → ℝ) :
    ∃ (C : Matrix R R K) (f : R ≃ R), Matched M w C f ∧
      smallAt v C (rowHeight (Fintype.card R) t) := by
  let M' : Matrix Rᵒᵈ Rᵒᵈ K := M
  have hm' : M'.det ≠ 0 := hm
  have hs' : smallAt v M' (exp t) := hs
  obtain ⟨C,hc⟩ := @sweep_exists K Rᵒᵈ X _ _ _ (inferInstanceAs (LinearOrder Rᵒᵈ))
    M' t v hm' ht hs'
    (levelRank (R:=Rᵒᵈ) w) univ
  obtain ⟨f,hf⟩ := Swept.permutation (R:=Rᵒᵈ) hc
  refine ⟨C,f,⟨?_,hc.diag,fun i j hj => (hf i).2.1 j (rank_strict hj)⟩,?_⟩
  · intro i j h
    exact hc.lower (i:=i) (j:=j) h
  · have hs := hc.coeff
    rw [card_univ] at hs
    exact hs

#print axioms match_depths

end ErdosWoods.Comparison.Orders.Metric
