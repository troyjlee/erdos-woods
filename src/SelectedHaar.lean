import Grid.Comparison.SixIntegral

/-!
# Integration of the finite contact functions

Keep integrability with every endpoint formula. Folding ten consecutive
multiplicative bands into the base band assigns the reciprocal factor
to the higher shift, exactly as in the discounted valuation of a prism.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open Real Set MeasureTheory ErdosWoods.Comparison.Four.Spectral

structure Total (a b : ℝ) (f : ℝ → ℝ) (m : ℝ) : Prop where
  integrable : WeightIntegrable f a b
  value : weightIntegral f a b = m

namespace Total

variable {a b m n : ℝ} {f g : ℝ → ℝ}

theorem zero (a b : ℝ) : Total a b (fun _ => 0) 0 := by
  constructor <;> simp [WeightIntegrable,weightIntegral]

theorem add (hf : Total a b f m) (hg : Total a b g n) :
    Total a b (fun z => f z + g z) (m+n) :=
  ⟨hf.integrable.add hg.integrable, by
    rw [weightIntegral_add hf.integrable hg.integrable,hf.value,hg.value]⟩

theorem scale (c : ℝ) (hf : Total a b f m) :
    Total a b (fun z => c * f z) (c*m) :=
  ⟨hf.integrable.const_mul c, by rw [weightIntegral_const_mul,hf.value]⟩

theorem replace (hf : Total a b f m) (eq : ∀ z, f z = g z) : Total a b g m := by
  rwa [← funext eq]

theorem onBand (hf : Total a b f m) (hab : a ≤ b) (eq : ∀ z ∈ Icc a b, f z = g z) :
    Total a b g m := by
  refine ⟨?_,(weightIntegral_congr hab eq).symm.trans hf.value⟩
  apply IntervalIntegrable.congr _ hf.integrable
  rw [uIoc_of_le hab]
  intro z hz
  exact congrArg (· / z^2) (eq _ (Ioc_subset_Icc_self hz))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (m : ι → ℝ)
    (h : ∀ i ∈ s, Total a b (f i) (m i)) :
    Total a b (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero a b
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem list {ι : Type*} (s : List ι) (f : ι → ℝ → ℝ) (m : ι → ℝ)
    (h : ∀ i ∈ s, Total a b (f i) (m i)) :
    Total a b (fun z => (s.map fun i => f i z).sum) (s.map m).sum := by
  induction s with
  | nil => simpa using zero a b
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem pulse {u v : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : a ≤ u) (hv : v ≤ b) (c : ℝ) :
    Total a b (fun z => if z ∈ Ico u v then c else 0)
      (if u < v then c * (1/u-1/v) else 0) := by
  have he : (fun z => (if z ∈ Ico u v then c else 0) / z^2) =
      (Ico u v).indicator (fun z => c / z^2) := by
    funext z
    simp only [Set.indicator]
    split <;> simp
  refine ⟨?_,?_⟩
  · have hc : WeightIntegrable (fun _ => c) a b := .of_continuous ha hab continuous_const
    unfold WeightIntegrable at *
    rw [he,intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hc).indicator measurableSet_Ico
  · rw [weightIntegral,he,intervalIntegral.integral_of_le hab,← integral_Ico_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ico,Set.inter_eq_self_of_subset_right
      (Ico_subset_Ico hu hv)]
    split
    · rename_i huv
      rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le huv.le]
      exact weightIntegral_const (ha.trans_le hu) huv.le c
    · rename_i huv
      simp [Ico_eq_empty_of_le (not_lt.mp huv)]

theorem rescale {c : ℝ} (hc : 0 < c) (h : Total (c*a) (c*b) f m) :
    Total a b (fun u => f (c*u)/c) m := by
  have he : (fun u => f (c*u) / c / u^2) =
      (fun u => c * (f (c*u) / (c*u)^2)) := by
    funext u
    rw [mul_pow]
    by_cases hu : u = 0
    · simp [hu]
    field_simp
  refine ⟨?_,?_⟩
  · have ht := h.integrable
    unfold WeightIntegrable at *
    rw [he]
    have hh := ht.comp_mul_left (c := c)
    rw [mul_div_cancel_left₀ _ hc.ne',mul_div_cancel_left₀ _ hc.ne'] at hh
    exact hh.const_mul c
  rw [weightIntegral,he,intervalIntegral.integral_const_mul,← h.value,weightIntegral]
  exact intervalIntegral.smul_integral_comp_mul_left (fun z => f z / z^2) c

theorem fold {p : ℝ} (hp : 1 ≤ p) (e N : ℕ)
    (h : Total (p^e) (p^(N+e)) f m) :
    Total 1 p (fun u => ∑ i ∈ Finset.range N, f (p^(i+e)*u) / p^(i+e)) m := by
  let x := fun i : ℕ => p^(i+e)
  have step (i : ℕ) (hi : i < N) : WeightIntegrable f (x i) (x (i+1)) := by
    have h₀ : p^e ≤ p^(N+e) := pow_le_pow_right₀ hp (by omega)
    have h₁ : x i ≤ x (i+1) := pow_le_pow_right₀ hp (by omega)
    apply IntervalIntegrable.mono_set h.integrable
    rw [uIcc_of_le h₀,uIcc_of_le h₁]
    exact Icc_subset_Icc (pow_le_pow_right₀ hp (by omega)) (pow_le_pow_right₀ hp (by omega))
  have val : (∑ i ∈ Finset.range N, weightIntegral f (x i) (x (i+1))) = m := by
    rw [← h.value,show p^e = x 0 by simp [x]]
    exact intervalIntegral.sum_integral_adjacent_intervals
      (f:=fun z => f z/z^2) (a:=x) step
  rw [← val]
  refine sum _ (fun i u => f (x i*u) / x i) _ ?_
  intro i hi
  apply rescale (c:=x i) (pow_pos (zero_lt_one.trans_le hp) _)
  rw [mul_one,show x i * p = x (i+1) by simp [x,add_right_comm i 1 e,pow_succ]]
  exact ⟨step i (Finset.mem_range.mp hi),rfl⟩

end Total
end ErdosWoods.Comparison.Orders.Haar
