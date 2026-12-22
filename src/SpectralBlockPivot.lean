import SpectralInsertBlock

/-!
# A main row keeps its residual length when scalar rows are interleaved
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix
open scoped Classical ComplexConjugate InnerProductSpace
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R] (e : R ≃ I ⊕ J)
  [DecidableEq J]
variable (A : Matrix I I ℂ) {p : R → Finset R} {q : I → Finset I}

theorem main_perp (i : I)
    (h : ∀ k, e.symm (.inl k) ∈ p (e.symm (.inl i)) ↔ k ∈ q i) :
    ‖perp (insertBlock e A) p (e.symm (.inl i))‖ = ‖perp A q i‖ := by
  apply le_antisymm
  · refine (perp_le_iff _ _ _ (norm_nonneg _)).mpr fun x hx => ?_
    have hp (k : I) (hk : k ∈ q i) :
        A k ⬝ᵥ (fun j => x (e.symm (.inl j))) = 0 := by
      rw [← insertBlock_left]
      exact hx _ ((h k).mpr hk)
    rw [insertBlock_left]
    exact (perp_dot A q i _ hp).trans (mul_le_mul_of_nonneg_left
      (quad_left e x) (norm_nonneg _))
  refine (perp_le_iff _ _ _ (norm_nonneg _)).mpr fun z hz => ?_
  let x (a : R) := Sum.elim z (fun _ => 0) (e a)
  have hl (k : I) : x (e.symm (.inl k)) = z k := by simp [x]
  have hr (k : J) : x (e.symm (.inr k)) = 0 := by simp [x]
  have hp : ∀ a ∈ p (e.symm (.inl i)), insertBlock e A a ⬝ᵥ x = 0 := by
    intro a
    obtain ⟨k|k,rfl⟩ := e.symm.surjective a
    · intro hk
      simpa only [insertBlock_left,hl] using hz k ((h k).mp hk)
    intro _
    rw [insertBlock_right,hr]
  have he := perp_dot (insertBlock e A) p _ x hp
  rw [quad_split e x] at he
  simpa [hl,hr,insertBlock_left,quad] using he

theorem scalar_perp (j : J) (h : e.symm (.inr j) ∉ p (e.symm (.inr j))) :
    ‖perp (insertBlock e A) p (e.symm (.inr j))‖ = 1 := by
  let a := e.symm (.inr j)
  have h0 (k : I) : e.symm (.inl k) ≠ a := by simp [a]
  apply le_antisymm
  · refine (perp_le_iff _ _ _ zero_le_one).mpr fun x _ => ?_
    rw [insertBlock_right,one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (quad_nonneg x)]
    exact single_le_sum (f:=fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  let x := fun l : R => if l = a then (1:ℂ) else 0
  have hp : ∀ l ∈ p a, insertBlock e A l ⬝ᵥ x = 0 := by
    intro l
    obtain ⟨k|k,rfl⟩ := e.symm.surjective l
    · intro _
      rw [insertBlock_left]
      simp [x,h0,dotProduct]
    intro hk
    rw [insertBlock_right]
    have hn : e.symm (.inr k) ≠ a := by
      intro he
      rw [he] at hk
      exact h hk
    simp [x,hn]
  have hh := perp_dot (insertBlock e A) p _ x hp
  have he : quad x = 1 := by
    rw [quad,sum_eq_single_of_mem a (mem_univ a) (fun i _ h => by simp [x,h])]
    simp [x]
  rw [he,sqrt_one,mul_one] at hh
  change ‖insertBlock e A (e.symm (.inr j)) ⬝ᵥ x‖ ≤ _ at hh
  rw [insertBlock_right,show x (e.symm (.inr j)) = 1 by simp [x,a],norm_one] at hh
  exact hh

#print axioms scalar_perp
#print axioms main_perp

end ErdosWoods.Comparison.Orders.Metric
