import P.M47387

/-!
# Joint two-sided threshold error

The two bad events of a threshold comparison are disjoint under the same
coupling. Weighting successive thresholds by the increments of the square
also replaces the full window length by (just over) two thirds of it.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w560912 w919496 w903466
variable {L : Type} [w694147 L]

private def excursion (r : ℝ) :=
  {p : ℝ × ℝ | r ^ 2 ≤ (p.1 - p.2) ^ 2}

private theorem measurable_excursion (r : ℝ) : MeasurableSet (excursion r) :=
  measurableSet_le measurable_const (by fun_prop)

private theorem crossing (x y : w560912 L) (b r : ℝ) (hr : 0 < r) :
    rel (y.step b) (x.step (b - r)) + rel (x.step (b + r)) (y.step b)
      ≤ (w663959 y x).real (excursion r) := by
  rw [← w399117, ← w399117, w240448 y x,
    map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Iio),
    preimage_swap_prod, ← measureReal_union
      (disjoint_prod.2 (.inl (Iio_disjoint_Ici le_rfl).symm))
      (measurableSet_Iio.prod measurableSet_Ici)]
  refine measureReal_mono fun p hp => ?_
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · change b ≤ p.1 at h₁
    change p.2 < b - r at h₂
    exact pow_le_pow_left₀ hr.le (by linarith : r ≤ p.1 - p.2) 2
  · change p.1 < b at h₁
    change b + r ≤ p.2 at h₂
    change _ ≤ (p.1 - p.2) ^ 2
    rw [← neg_sq (p.1 - p.2)]
    exact pow_le_pow_left₀ hr.le (by linarith) 2

private theorem weight_total (N : ℕ) :
    ∑ i ∈ Finset.range N, (2*(i:ℝ)+1) = (N:ℝ)^2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem radius_total (N : ℕ) :
    ∑ i ∈ Finset.range N, (2*(i:ℝ)+1)*(i+1) = N * ((N:ℝ)+1) * (4*N-1)/6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem layers (N : ℕ) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    ∑ i ∈ Finset.range N, (2*(i:ℝ)+1) *
      (excursion ((i+1)*r)).indicator (fun _ => (1:ℝ)) p ≤ (p.1-p.2)^2 / r^2 := by
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    by_cases h : p ∈ excursion (((N:ℝ)+1)*r)
    · refine le_trans (b := ∑ i ∈ Finset.range (N+1), (2*(i:ℝ)+1)) ?_ ?_
      · refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_of_le_one_right (by positivity) (by simp [Set.indicator]; split <;> simp)
      · rw [weight_total, le_div_iff₀ (by positivity), ← mul_pow]
        push_cast; exact h
    · rw [Finset.sum_range_succ, indicator_of_notMem h, mul_zero, add_zero]
      exact ih

private theorem layers_mean (N : ℕ) (x y : w560912 L) {r : ℝ} (hr : 0 < r) :
    ∑ i ∈ Finset.range N, (2*(i:ℝ)+1) *
      (w663959 y x).real (excursion ((i+1)*r)) ≤ dist y x ^ 2 / r ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (w663959 y x) :=
    ((w317781 y x).sub (w039952 y x)).integrable_sq
  have hi : ∀ i : ℕ, Integrable (fun p => (2*(i:ℝ)+1) *
      (excursion ((i+1)*r)).indicator (fun _ => (1:ℝ)) p) (w663959 y x) :=
    fun i => ((integrable_const _).indicator (measurable_excursion _)).const_mul _
  have h := integral_mono (integrable_finsetSum (Finset.range N) (fun i _ => hi i))
    (int.div_const (r ^ 2)) (fun p => layers N hr p)
  rw [integral_finsetSum _ (fun i _ => hi i), integral_div, ← w375710] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i _
  rw [integral_const_mul]
  exact congrArg (fun t => (2*(i:ℝ)+1)*t) (integral_indicator_one (μ:=w663959 y x) (measurable_excursion (((i:ℝ)+1)*r))).symm

theorem crossingWindow (x y : w560912 L) {b D B U r e : ℝ}
    (hr : 0 < r) (he : dist y x ≤ e)
    (h : ∀ t : ℝ, 0 < t → D ≤ B + U * t +
      (rel (y.step b) (x.step (b-t)) + rel (x.step (b+t)) (y.step b))) :
    D ≤ B + U * (668664 / 1000000 * r) + (e / r)^2 := by
  let δ := r / 250
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : ∑ i ∈ Finset.range 250, ((2*(i:ℝ)+1) * (D-B) - (2*(i:ℝ)+1)*(i+1)*(U*δ))
      ≤ dist y x ^ 2 / δ^2 := by
    refine le_trans (Finset.sum_le_sum ?_) (layers_mean 250 x y hd)
    intro i _
    have hδ : 0 < ((i:ℝ)+1)*δ := by positivity
    have h₂ := (h _ hδ).trans (add_le_add le_rfl (crossing x y b _ hδ))
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*(i:ℝ)+1)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, weight_total,
    radius_total] at h₁
  have h₂ := h₁.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg he 2)
    (sq_nonneg _))
  unfold δ at h₂
  rw [div_pow r, div_div_eq_mul_div, mul_div_right_comm (e^2) (250^2) (r^2)] at h₂
  rw [div_pow]
  push_cast at h₂
  linarith only [h₂, show (668664 / 1000000 : ℝ) = 251*999/(6*250^2) by norm_num]

end ErdosWoods.Three.Decoupled
