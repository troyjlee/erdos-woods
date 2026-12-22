import SpectralSwept

/-!
# The integral elimination assigns every column exactly once
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [IsDomain K] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R K} {i k : R} {s : Finset R} {t : ℝ}
  {v : X → K →+* ℂ}

theorem Swept.row_ne (d : Swept v M q t s C) (h : M.det ≠ 0) (i : R) :
    (univ.filter (fun k => (C*M) i k ≠ 0)).Nonempty := by
  by_contra he
  have hz (k : R) : (C*M) i k = 0 := by
    by_contra hn
    exact he ⟨k,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have hh : C*M*M.adjugate = M.det • C := by
    rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
  apply mul_ne_zero h (d.diag i)
  calc
    _ = (C*M*M.adjugate) i i := by rw [hh];rfl
    _ = 0 := by simp [Matrix.mul_apply,hz]

theorem sweep_exists (h : M.det ≠ 0) (ht : 0 ≤ t) (hm : smallAt v M (exp t))
    (q : R → ℕ) (s : Finset R) :
    ∃ C, Swept v M q t s C := by
  induction s using Finset.induction_on_max with
  | empty =>
    refine ⟨1,?_,fun i => by simp,?_,?_,by simp⟩
    · intro i j hij
      change i < j at hij
      simp [hij.ne]
    · intro σ i j
      have hr : rowHeight (∅ : Finset R).card t = exp t := by simp [rowHeight]
      rw [hr]
      by_cases he : i = j
      · subst j
        simpa using one_le_exp ht
      simp [he,(exp_pos _).le]
    · simpa [rowHeight] using hm
  | insert i s hs ih =>
    obtain ⟨C,d⟩ := ih
    obtain ⟨k,hk,hk'⟩ := exists_min_image _ q (d.row_ne h i)
    refine ⟨_,d.next ht hs (mem_filter.mp hk).2 ?_⟩
    intro j hj
    exact of_not_not fun hn => hj.not_ge (hk' j (mem_filter.mpr ⟨mem_univ _,hn⟩))

omit [IsDomain K] in
theorem Swept.permutation (d : Swept v M q t univ C) :
    ∃ f : R ≃ R, ∀ i, First (C*M) q i (f i) := by
  choose p hp using fun i => d.hit i (mem_univ i)
  have hi : Function.Injective p := by
    intro i j he
    rcases lt_trichotomy i j with hl|he'|hl
    · exact False.elim ((hp j).1 (he ▸ (hp i).2.2 j hl))
    · exact he'
    · exact False.elim ((hp i).1 (he.symm ▸ (hp j).2.2 i hl))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩

#print axioms sweep_exists

end ErdosWoods.Comparison.Orders.Metric
