import SpectralClipMoments

/-!
# Uniform error from interlacing clipped increases and decreases

An index pays a positive error only in the one round whose interval
contains its distance from the center. Charging this round to a
difference of indicators avoids a factor for the number of rounds.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {m u a h k l p b : ℕ}

def defect (m h k : ℕ) :=
  ((h:ℝ)+k)*(moment m k-moment m h) - (square m k-square m h)

theorem cost_at (hk : h ≤ k) (j : ℕ) :
    let term := ((h:ℝ)+k)*((min k j:ℕ)-((min h j:ℕ):ℝ)) -
      (((min k j:ℕ):ℝ)^2-((min h j:ℕ):ℝ)^2)
    0 ≤ term ∧ term ≤ ((k:ℝ)-h)^2 *
      ((if j ≤ k then (1:ℝ) else 0) - if j ≤ h then (1:ℝ) else 0) := by
  dsimp only
  rcases le_or_gt j h with l|l
  · simp [l,l.trans hk]
  rcases le_or_gt j k with r|r
  · rw [min_eq_right r,min_eq_left l.le,ite_eq_left r,ite_eq_right l.not_ge,sub_zero,mul_one]
    have a : (h:ℝ) ≤ j := by exact_mod_cast l.le
    have b : (j:ℝ) ≤ k := by exact_mod_cast r
    have he : ((h:ℝ)+k)*(j-h)-((j:ℝ)^2-h^2) = ((j:ℝ)-h)*(k-j) := by ring
    rw [he,sq]
    exact ⟨mul_nonneg (by linarith) (by linarith),
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · rw [min_eq_left r.le,min_eq_left l.le,ite_eq_right r.not_ge,ite_eq_right l.not_ge]
    constructor <;> nlinarith

theorem charge (m : ℕ) (hk : h ≤ k) :
    0 ≤ defect m h k ∧ defect m h k ≤ ((k:ℝ)-h)^2 * (passed m k - passed m h) := by
  unfold defect moment square passed
  simp only [← sum_sub_distrib,mul_sum]
  exact ⟨sum_nonneg (fun i _ => (cost_at hk (i.val-m)).1),
    sum_le_sum fun i _ => (cost_at hk (i.val-m)).2⟩

theorem total (m d n : ℕ) :
    0 ≤ (∑ j ∈ range n, defect m (j*d) ((j+1)*d)) ∧
    (∑ j ∈ range n, defect m (j*d) ((j+1)*d)) ≤ (d:ℝ)^2 * rank (2*m) := by
  have hj (j : ℕ) : j*d ≤ (j+1)*d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨sum_nonneg (fun j _ => (charge m (hj j)).1),?_⟩
  calc
    _ ≤ ∑ j ∈ range n, (d:ℝ)^2 * (passed m ((j+1)*d)-passed m (j*d)) := by
      refine sum_le_sum fun j _ => ?_
      have he : ((↑((j+1)*d):ℝ)-↑(j*d)) = d := by push_cast; ring
      simpa only [he] using (charge m (hj j)).2
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub (fun j => passed m (j*d))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply le_trans _ (cap _ (n*d))
      exact sub_le_self _ (sum_nonneg fun i _ => by split <;> simp)

#print axioms total
end ErdosWoods.Comparison.Orders.Filtration.Clip
