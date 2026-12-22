import SpectralWeighted

/-!
# Integral row elimination with simultaneous embedding bounds
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {K R X : Type} [CommRing K] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R K} {i k : R} {s : Finset R} {t : ℝ}
  {v : X → K →+* ℂ}

def rowHeight (n : ℕ) (t : ℝ) := exp (2^n * (t+1) - 1)

theorem rowHeight_step (n : ℕ) (t : ℝ) :
    rowHeight n t * rowHeight n t + rowHeight n t * rowHeight n t ≤ rowHeight (n+1) t := by
  have e : rowHeight (n+1) t = exp 1 * (rowHeight n t * rowHeight n t) := by
    rw [rowHeight,rowHeight,←exp_add,←exp_add]
    congr 1
    ring
  rw [e,←two_mul]
  exact mul_le_mul_of_nonneg_right exp_one_gt_two.le (by unfold rowHeight; positivity)

theorem rowHeight_mono (n : ℕ) (ht : 0 ≤ t) : rowHeight n t ≤ rowHeight (n+1) t := by
  apply exp_le_exp.mpr
  rw [pow_succ]
  nlinarith [show 0 ≤ (2:ℝ)^n*t by positivity,show 0 ≤ (2:ℝ)^n by positivity]

def smallAt (v : X → K →+* ℂ) (A : Matrix R R K) (h : ℝ) := ∀ σ i j, ‖v σ (A i j)‖ ≤ h

def views (E : Type) [Field E] (σ : E →+* ℂ) : 𝓞 E →+* ℂ :=
  σ.comp (algebraMap (𝓞 E) E)

abbrev Short {E : Type} [Field E] (A : Matrix R R (𝓞 E)) := smallAt (views E) A

def sweep (W A : Matrix R R K) (i k : R) : Matrix R R K :=
  Matrix.of fun j l => if i < j then W i k * A j l - W j k * A i l else A j l

theorem sweep_mul (W C M : Matrix R R K) (i k : R) :
    sweep W C i k * M = sweep W (C*M) i k := by
  ext j l
  by_cases h : i < j
  · simp [sweep,mul_apply,h,sub_mul,Finset.mul_sum,Finset.sum_sub_distrib,mul_assoc]
  · simp [sweep,mul_apply,h]

omit [Fintype R] in
theorem sweep_short {n : ℕ} {W : Matrix R R K} (ht : 0 ≤ t)
    (hw : smallAt v W (rowHeight n t)) (hc : smallAt v C (rowHeight n t)) :
    smallAt v (sweep W C i k) (rowHeight (n+1) t) := by
  intro σ j l
  by_cases h : i < j
  · simp only [sweep,of_apply,ite_eq_left h,map_mul,map_sub]
    refine le_trans (norm_sub_le _ _) (le_trans ?_ (rowHeight_step n t))
    rw [norm_mul,norm_mul]
    exact add_le_add
      (mul_le_mul (hw σ i k) (hc σ j l) (norm_nonneg _) (exp_pos _).le)
      (mul_le_mul (hw σ j k) (hc σ i l) (norm_nonneg _) (exp_pos _).le)
  · simpa only [sweep,of_apply,ite_eq_right h] using (hc σ j l).trans (rowHeight_mono n ht)

#print axioms sweep_short

end ErdosWoods.Comparison.Orders.Metric
