import SpectralMatchDepth

/-!
# Total midpoint savings for a matched list at arbitrary depths

Retain the positive depth gains. Even when the two orders have ties,
discarding nonpositive gains only improves the required lower bound.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {R : Type} [Fintype R] {h : R → ℝ} {H : ℝ}

def promote (h : R → ℝ) (H : ℝ) (s : Finset R) (i : R) :=
  if i ∈ s then H else h i

def gain (h : R → ℝ) (w : R → ℝ) (f : R ≃ R) (i : R) :=
  max 0 ((w (f i) - h i)/2)

omit [Fintype R] in
theorem gain_bounds (hh : ∀ i, h i ∈ Set.Icc 0 H) (s : Finset R) (f : R ≃ R) (i : R) :
    gain h (promote h H s) f i ∈ Set.Icc 0 (H/2) := by
  have hu : promote h H s (f i) ≤ H := by
    unfold promote
    split
    · exact le_rfl
    · exact (hh _).2
  refine ⟨le_max_left _ _,max_le ?_ ?_⟩ <;> linarith [(hh i).1,(hh i).2]

omit [Fintype R] in
theorem midpoint {w : R → ℝ} {f : R ≃ R} {i : R}
    (hp : 0 < gain h w f i) (H : ℝ) :
    (w (f i) + (H-h i))/2 = H/2 + gain h w f i := by
  have hh : 0 < (w (f i) - h i)/2 :=
    lt_of_not_ge fun he => hp.not_ge (max_le le_rfl he)
  rw [gain,max_eq_right hh.le]
  ring

theorem gain_sum (h : R → ℝ) (H : ℝ) (s : Finset R) (f : R ≃ R) :
    (∑ i ∈ s, (H-h i))/2 ≤ ∑ i, gain h (promote h H s) f i := by
  have he (i : R) : promote h H s i - h i = if i ∈ s then H-h i else 0 := by
    simp [promote,ite_sub]
  have ha : (∑ i, (promote h H s i - h i)) = ∑ i ∈ s, (H-h i) := by
    simp only [he,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
  rw [←ha,sum_sub_distrib,←Equiv.sum_comp f (promote h H s),←sum_sub_distrib,sum_div]
  exact sum_le_sum fun i _ => le_max_right _ _

#print axioms gain_sum

end ErdosWoods.Comparison.Orders.Metric
