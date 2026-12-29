import Three.Volume.Residual

/-!
# Gaussian loss in the two depth classes

At depth zero the residual is almost surely zero. At depth one its
standard deviation is exactly the profile scale. Integrate a fifth-degree
Taylor minorant of exp(-x) on the central interval to certify its tail.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ErdosWoods.Three.Refine.Normal
open Volume

theorem tail_zero {σ r : ℝ} (hs : 0 < σ) (hr : 0 < r) :
    residual 0 (σ^2) (r*σ) = 0 := by
  have hi : (0:ℝ) ∉ Ici (r*σ) := not_le.mpr (mul_pos hr hs)
  simp [Volume.residual, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
    hi]

private def T (x : ℝ) := 1-x+x^2/2-x^3/6+x^4/24-x^5/120

private lemma minorant {x : ℝ} (hx : 0 ≤ x) : T x ≤ Real.exp (-x) := by
  let f : ℝ → ℝ := fun u => Real.exp u * T u
  have hd (u : ℝ) : HasDerivAt f (-(Real.exp u * u^5 / 120)) u := by
    have h := hasDerivAt_id' u
    have h₀ := hasDerivAt_const u (1:ℝ)
    have h₁ := (h₀.sub h).add ((h.fun_pow 2).div_const 2)
    have h₂ := (h₁.sub ((h.fun_pow 3).div_const 6)).add ((h.fun_pow 4).div_const 24)
    have h₃ := (Real.hasDerivAt_exp u).fun_mul (h₂.sub ((h.fun_pow 5).div_const 120))
    convert h₃ using 1
    · rfl
    · simp only [Pi.sub_apply, Pi.add_apply]
      ring
  have h : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    rw [(hd u).deriv, neg_nonpos]
    positivity
  rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos x)]
  have ht := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa [f,T] using ht

private def F₀ (t : ℝ) := t-t^3/6+t^5/40-t^7/336+t^9/3456-t^11/42240

private lemma derivative (x : ℝ) : HasDerivAt F₀ (T (x^2 / 2)) x := by
  have h := hasDerivAt_id' x
  have h₁ := (h.sub ((h.fun_pow 3).div_const 6)).add ((h.fun_pow 5).div_const 40)
  have h₂ := (h₁.sub ((h.fun_pow 7).div_const 336)).add ((h.fun_pow 9).div_const 3456)
  convert h₂.sub ((h.fun_pow 11).div_const 42240) using 1
  · rfl
  · dsimp [T]
    ring

variable {edge price : ℝ}

private def Covers (edge price : ℝ) : Prop :=
  1 - 2*price ≤ (250664/100000:ℝ)⁻¹ * (F₀ edge - F₀ (-edge))

private lemma mass (h : 0 < edge) (hp : Covers edge price) (ht : 2*price ≤ 1) :
    1 - 2*price ≤ (gaussianReal 0 1).real (Ioo (-edge) edge) := by
  let f : ℝ → ℝ := fun x => T (x^2/2)
  have hf : IntervalIntegrable f volume (-edge) edge := by
    apply Continuous.intervalIntegrable
    unfold f T
    fun_prop
  have hh' : (∫ x in (-edge)..edge, f x) = F₀ edge - F₀ (-edge) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x) hf
  have hh : -edge ≤ edge := by linarith
  have hl : 1 - 2*price ≤ ∫ x in (-edge)..edge, gaussianPDFReal 0 1 x := by
    apply le_trans (b := ∫ x in (-edge)..edge, (250664/100000:ℝ)⁻¹ * f x)
    · rw [intervalIntegral.integral_const_mul, hh']
      exact hp
    refine intervalIntegral.integral_mono_on hh (hf.const_mul _)
      (integrable_gaussianPDFReal 0 1).intervalIntegrable ?_
    intro x _
    have hu : Real.sqrt (2 * Real.pi) ≤ 250664/100000 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.pi_lt_d4]⟩
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
    refine le_trans (mul_le_mul_of_nonneg_left
      (minorant (x := x^2/2) (by positivity)) (by positivity)) ?_
    simp only [← one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hu) (by positivity)
  rw [intervalIntegral.integral_of_le hh, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hl
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (by linarith)]
  exact hl

private lemma tail (h : 0 < edge) (hp : Covers edge price) (ht : 2*price ≤ 1) :
     (gaussianReal 0 1).real (Ici edge) ≤ price := by
  let μ := gaussianReal 0 1
  have hneg : Measure.map (fun x => -x) μ = μ := by
    simp [μ, gaussianReal_map_neg]
  have he : μ.real (Ici edge) = μ.real (Iic (-edge)) := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Ici edge = Iic (-edge) := by
      ext x
      simp only [mem_preimage, mem_Ici, mem_Iic]
      constructor <;> intro hx <;> linarith
    calc
      _ = (Measure.map (fun x => -x) μ).real (Ici edge) := by rw [hneg]
      _ = _ := by rw [map_measureReal_apply measurable_neg measurableSet_Ici, hpre]
  have h₁ : Disjoint (Iic (-edge)) (Ioo (-edge) edge) :=
    disjoint_left.mpr fun _ hx hy => not_lt.mpr hx hy.1
  have h₂ : Disjoint (Iic (-edge) ∪ Ioo (-edge) edge) (Ici edge) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases hx with hx|hx
    · have hl : edge ≤ -edge := hy.trans hx
      linarith
    · exact not_lt.mpr hy hx.2
  have hw := measureReal_mono (μ := μ) (subset_univ (Iic (-edge) ∪ Ioo (-edge) edge ∪ Ici edge))
  rw [measureReal_union h₂ measurableSet_Ici, measureReal_union h₁ measurableSet_Ioo,
    probReal_univ, ← he] at hw
  dsimp [μ] at hw
  linarith [mass h hp ht]

private lemma scaled {σ : ℝ} (hs : 0 < σ) (h : 0 < edge) (hp : Covers edge price) (ht : 2*price ≤ 1) :
    residual 1 (σ^2) (edge*σ) ≤ price := by
  have h₁ : (2*σ^2*((1:ℕ)/((1:ℕ)+1:ℝ))).toNNReal =
      NNReal.mk (σ^2) (sq_nonneg σ) := by
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  have h₂ := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
  rw [mul_zero,mul_one] at h₂
  have he : (fun x => σ*x) ⁻¹' Ici (edge*σ) = Ici edge := by
    ext x
    simp only [mem_preimage, mem_Ici]
    rw [mul_comm σ, mul_le_mul_iff_left₀ hs]
  rw [Volume.residual, h₁, ← h₂, map_measureReal_apply (by fun_prop) measurableSet_Ici, he]
  exact tail h hp ht

theorem tail_one {σ : ℝ} (hs : 0 < σ) :
    residual 1 (σ^2) (112713/100000*σ) ≤ 130/1000 :=
  scaled hs (by norm_num) (by norm_num [Covers,F₀]) (by norm_num)

theorem tail_tilt {σ : ℝ} (hs : 0 < σ) :
    residual 1 (σ^2) (10970881/10000000*σ) ≤ 1363053/10000000 :=
  scaled hs (by norm_num) (by norm_num [Covers,F₀]) (by norm_num)

end ErdosWoods.Three.Refine.Normal
