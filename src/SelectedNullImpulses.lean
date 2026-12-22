import SelectedNullCanopy

/-!
# Realizing bounded coefficients by separate unit leaves
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical


variable {I X : Type} [Fintype I]

def sample (b : I → X → ℕ) (q : I → ℕ) (x : X) := ∑ i, q i * b i x

theorem impulses (b : I → X → ℕ) (hb : ∀ i x, b i x ≤ 1)
    (q : I → ℕ) {M N : ℕ} (hq : ∀ i, q i ≤ M) (hN : M * Fintype.card I ≤ N)
    (W : (X → ℕ) → ℝ) {δ : ℝ} (h : ∀ q : I → ℕ, (∀ i, q i ≤ 1) → W (sample b q) ≤ δ) :
    ∃ v : Fin N → X → ℕ, (∀ j x, v j x ≤ 1) ∧ (∀ j, W (v j) ≤ δ) ∧
      ∀ x, ∑ j, v j x = sample b q x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin M × I) (β:=Fin N) (by simpa using hN)
  let c : Fin M × I → I → ℕ := fun z i => if z.1.val < q z.2 ∧ z.2 = i then 1 else 0
  let a := Function.extend e c (fun _ => (0 : I → ℕ))
  have hv (z : Fin M × I) : a (e z) = c z := e.injective.extend_apply _ _ _
  have he (j : Fin N) (hj : ¬ ∃ z, e z = j) : a j = 0 := by
    simp [a,hj]
  have hc (z : Fin M × I) (x : X) : sample b (c z) x =
      if z.1.val < q z.2 then b z.2 x else 0 := by
    by_cases h' : z.1.val < q z.2 <;> simp [sample,c,h']
  refine ⟨fun j => sample b (a j), ?_, ?_, ?_⟩
  · intro j x
    by_cases hj : ∃ z, e z = j
    · obtain ⟨z,rfl⟩ := hj
      simp only [hv,hc]
      split
      · exact hb ..
      · decide
    · simp [he _ hj,sample]
  · intro j
    apply h
    intro i
    by_cases hj : ∃ z, e z = j
    · obtain ⟨z,rfl⟩ := hj
      rw [hv]
      unfold c
      split <;> decide
    · simp [he _ hj]
  intro x
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro j _ hj
    simp [he j (by simpa using hj),sample]), sum_image (e.injective.injOn)]
  simp_rw [hv,hc]
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin M, if j.val < q i then b i x else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < q i then b i x else 0), ← sum_filter]
  have hs : (range M).filter (· < q i) = range (q i) := by
    ext j
    simp only [mem_filter,mem_range]
    have := hq i
    omega
  rw [hs,sum_const,card_range,smul_eq_mul]

#print axioms impulses
end ErdosWoods.Comparison.Orders.Null
