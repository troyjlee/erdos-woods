import SpectralMidpointGain

/-!
# Recovering the missing column of a triangular residue matrix
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {M C : Matrix R R K} {v : X → K →+* ℂ} {t : ℝ} {w h : R → ℝ} {H : ℝ}

omit [IsDomain K] in
theorem row_entry {j i : R} (hl : M.IsLowerTriangular) (hc : ∀ k, j < k → C i k = 0) :
    (C*M) i j = C i j * M j j := by
  rw [mul_apply]
  refine sum_eq_single j ?_ (by simp)
  intro k _ hn
  rcases lt_or_gt_of_ne hn with hk|hk
  · rw [hl hk,mul_zero]
  · rw [hc _ hk,zero_mul]

theorem dropped {j i : R} (hl : M.IsLowerTriangular)
    (hz : M j j = 0) (hd : ∀ k, j < k → M k k ≠ 0)
    (hc : ∀ k, j < k → (C*M) i k = 0) :
    (C*M) i j = 0 := by
  suffices ∀ k, j < k → C i k = 0 by rw [row_entry hl this,hz,mul_zero]
  intro k hk
  by_contra hn
  let s := univ.filter (fun l => j < l ∧ C i l ≠ 0)
  have hn' : s.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk,hn⟩⟩
  let b := s.max' hn'
  obtain ⟨hb,hb'⟩ := (mem_filter.mp (s.max'_mem hn')).2
  have hp (l : R) (h : b < l) : C i l = 0 :=
    of_not_not fun ho => h.not_ge (le_max' s l (mem_filter.mpr ⟨mem_univ _,hb.trans h,ho⟩))
  apply mul_ne_zero hb' (hd b hb)
  rw [←row_entry hl hp]
  exact hc b hb

def repair (M : Matrix R R K) (j : R) : Matrix R R K :=
  Matrix.of fun i k => if i = j ∧ k = j then 1 else M i k

omit [IsDomain K] [Fintype R] in
theorem repair_lower (hl : M.IsLowerTriangular) (j : R) :
    (repair M j).IsLowerTriangular := by
  intro i k h
  change i < k at h
  have hh : ¬ (i = j ∧ k = j) := fun he => h.ne (he.1.trans he.2.symm)
  simp [repair,hh,hl h]

theorem repair_det {j : R} (hl : M.IsLowerTriangular) (hd : ∀ k, k ≠ j → M k k ≠ 0) :
    (repair M j).det ≠ 0 := by
  rw [det_of_isLowerTriangular _ (repair_lower hl j)]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases hi : i = j
  · simp [repair,hi]
  simp [repair,hi,hd i hi]

omit [IsDomain K] in
theorem repair_mul {j k : R} (hk : k ≠ j) (i : R) :
    (C * repair M j) i k = (C*M) i k := by
  simp [mul_apply,repair,hk]

#print axioms dropped

end ErdosWoods.Comparison.Orders.Metric
