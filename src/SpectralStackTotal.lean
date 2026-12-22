import SpectralPriority

/-!
# Difference costs and total costs are unchanged by a unimodular output basis
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open Filtration (Column)
open scoped Classical ComplexConjugate
variable {I : Type} [Fintype I] {β : Type} [Fintype β] [LinearOrder β]
  (N : β → ℕ) {E : Type} [Field E] [NumberField E]
  (Y : I → Column N → 𝓞 E) (b : I → ℝ)
  (A B : Matrix (Column N) (Column N) (𝓞 E)) (σ : E →+* ℂ) [DecidableEq I]

omit [NumberField E] in
theorem difference_pivot (i : I) :
    gs (weighted (stack Y A) (scales b) σ) (predecessors I N) (.inl i) =
    gs (weighted (stack Y B) (scales b) σ) (predecessors I N) (.inl i) := by
  have e (k : I) :
      weighted (stack Y A) (scales b) σ (.inl k) =
      weighted (stack Y B) (scales b) σ (.inl k) := by
    funext a
    cases a <;> rfl
  have h : previous (weighted (stack Y A) (scales b) σ) (predecessors I N) (.inl i) =
      previous (weighted (stack Y B) (scales b) σ) (predecessors I N) (.inl i) := by
    unfold previous
    refine congrArg _ (Set.image_congr ?_)
    rintro (k|k) hk
    · simp only [vec,e]
    · have hl : key I N (.inl i) < key I N (.inr k) := Sum.Lex.inl_lt_inr _ _
      exact False.elim (hl.not_gt ((mem_predecessors I N _ _).mp hk))
  simp only [gs,perp,h,vec,e]

omit [NumberField E] in
theorem stack_total [DecidableEq (Column N)] (h : A.det = 1) :
    ∑ i, gs (weighted (stack Y A) (scales b) σ) (predecessors I N) i =
      ∑ i : I, b i := by
  have hd (d : DecidableEq (I ⊕ Column N)) :
      @Matrix.det _ d _ _ _ (stack Y A) = 1 := by
    rw [Subsingleton.elim d (fun a b => instDecidableEqSum a b)]
    exact stack_det Y A h
  let := rowOrder I N
  rw [show predecessors I N = earlier from rfl,
    weighted_sum (stack Y A) _ σ (hd _) (scales_positive b),Fintype.sum_sum_type]
  simp [scales]

omit [NumberField E] in
theorem output_total [DecidableEq (Column N)] (ha : A.det = 1) (hb : B.det = 1) :
    ∑ j, gs (weighted (stack Y A) (scales b) σ) (predecessors I N) (.inr j) =
    ∑ j, gs (weighted (stack Y B) (scales b) σ) (predecessors I N) (.inr j) := by
  have h := (stack_total N Y b A σ ha).trans (stack_total N Y b B σ hb).symm
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simp_rw [difference_pivot N Y b A B σ] at h
  exact add_left_cancel h

#print axioms output_total

end ErdosWoods.Comparison.Orders.Metric
