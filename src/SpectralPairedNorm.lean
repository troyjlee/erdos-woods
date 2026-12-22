import SpectralWeighted

/-!
# Conjugate pairs of least-norm rows in the weighted matrix
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

def blend (c : R → ℂ) : EuclideanSpace ℂ R :=
  ∑ j, c j • vec (weighted M S σ) j

omit [LinearOrder R] in
theorem blend_apply (c : R → ℂ) (k : R) :
    blend M S σ c k = ∑ j, c j * weighted M S σ j k := by
  simp [blend,vec]

omit [LinearOrder R] in
theorem blend_conj (c : R → ℂ) :
    ‖blend M S (ComplexEmbedding.conjugate σ) (fun j => conj (c j))‖ =
      ‖blend M S σ c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun k _ => ?_
  have he : blend M S (ComplexEmbedding.conjugate σ) (fun j => conj (c j)) k =
      conj (blend M S σ c k) := by
    simp [blend_apply,weighted,ComplexEmbedding.conjugate]
  rw [he,Complex.norm_conj]

theorem blend_min (i : R) (c : R → ℂ)
    (hi : c i = 1) (hc : ∀ j, i < j → c j = 0) :
    ‖perp (weighted M S σ) earlier i‖ ≤ ‖blend M S σ c‖ := by
  apply perp_min
  apply (previous_iff _ _ _ _).mpr
  refine ⟨fun j => (if j = i then 1 else 0) - c j,?_,?_⟩
  · intro j hj
    rcases lt_or_eq_of_le (le_of_not_gt (mt mem_earlier.mpr hj)) with h|rfl
    · simp [h.ne',hc j h]
    simp [hi]
  · simp [sub_smul,sum_sub_distrib,ite_smul,blend]

theorem blend_exact (i : R) :
    ∃ c : R → ℂ, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
      blend M S σ c = perp (weighted M S σ) earlier i := by
  obtain ⟨c,hc,he⟩ := perp_exists (weighted M S σ) earlier i
  refine ⟨fun j => (if j = i then 1 else 0) - c j,?_,?_,?_⟩
  · simp [hc i (by simp)]
  · intro j hj
    simp [hj.ne',hc j (by simp [hj.not_gt])]
  ext k
  rw [blend_apply,he k]
  simp [sub_mul,sum_sub_distrib]

theorem perp_pair (i : R) : ‖perp (weighted M S (ComplexEmbedding.conjugate σ)) earlier i‖ ≤
    ‖perp (weighted M S σ) earlier i‖ := by
  obtain ⟨c,hi,hc,he⟩ := blend_exact M S σ i
  rw [←he,←blend_conj]
  exact blend_min M S _ i _ (by simp [hi]) (fun j hj => by simp [hc j hj])

#print axioms perp_pair

end ErdosWoods.Comparison.Orders.Metric
