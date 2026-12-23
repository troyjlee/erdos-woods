import Three.Volume.Profile

/-!
# Gaussian mass and the cost of the translated boxes

Adapted from Project 11, P.M38660. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open w357961.w560388.w846893 (v973332)
open private w372844 w558828 w050437 w447165 w029942 w643849 w430921 from P.M38660

theorem gaussian : GaussianStep := by
  intro scale ι _ _ dep n a e σ P width₀ w578199 w240261 hP
  obtain ⟨h80, w376869, -, w777271, h3, -, w850987, -⟩ := scale _ _ _ _ _ _ w240261 hP
  set b := Fintype.card (v973332 dep) with hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast w240261.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast w240261.order
  have ha : 3/2 ≤ a := w240261.tail.1
  have he : 0 < e := w240261.tolerance.1
  have hσ : 0 < σ := by
    have w055743 : (0 : ℝ) < b := by linarith
    have w143865 : (0 : ℝ) < n := by linarith
    have ha0 : 0 < a := by linarith
    have := w240261.large
    have : 0 < 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 := by positivity
    linarith
  have hA : P.A = n * a * σ := by subst hP; rfl
  have hR : P.R = σ ^ 2 := by subst hP; rfl
  have hΔ : P.Δ = radius b n a e width₀ * σ := by subst hP; rfl
  have w028128 : 80 ≤ P.Δ := by nlinarith
  have w595136 : 0 ≤ P.N := by linarith
  have w752557 : P.Δ ≤ P.A := by linarith
  have w593804 : 2 * P.Δ ≤ P.R := by rw [hR]; nlinarith
  have w387729 : 0 ≤ P.A - 2 * P.N := by linarith
  have w329077 : ∀ β : v973332 dep, 0 < ((w957165 dep β : ℝ) + 1) * σ ^ 2 := fun β => by positivity
  have w961853 : ∀ β : v973332 dep, (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal ≠ 0 := fun β =>
    (Real.toNNReal_pos.2 (w329077 β)).ne'
  have w920957 : ∀ β : v973332 dep,
      ((((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal : ℝ) = ((w957165 dep β : ℝ) + 1) * σ ^ 2 := fun β =>
    Real.coe_toNNReal _ (w329077 β).le
  have w800715 : ∀ β : v973332 dep,
      (P.Δ - 6) * gaussianPDFReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal P.A *
        (P.Δ * gaussianPDFReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal (2 * P.Δ)) ≤
      ((gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
        (gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
        {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
          P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := fun β =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (w558828 (w961853 β) (by linarith) w752557 w593804)
  refine ⟨(w733344 (w957165 dep) (σ ^ 2)).real
    (P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}), ?_, le_rfl, fun hw I => ?_, ?_⟩
  · rw [w430921 P (fun _ y => P.Δ + 6 ≤ y ∧ y < 2 * P.Δ), w643849]
    have h2 : 4 * quarter dep n a e width₀ = ∏ β : v973332 dep,
        Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
          radius b n a e width₀ ^ 2 / (8 * (β.1.2 + 1)) := by
      unfold quarter
      ring
    rw [h2]
    refine Finset.prod_le_prod₀ (fun β _ => by positivity) fun β _ => le_trans ?_ (w800715 β)
    refine w029942 hσ (by simp) (w920957 β) hA ?_ w028128 (by linarith)
    rw [hΔ]
    field_simp
  · rw [w430921 P
      (fun β y => y - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)),
      w430921 P (fun _ y => P.Δ + 6 ≤ y ∧ y < 2 * P.Δ), w643849, w643849]
    have hAN : 8 * b * (P.A * P.N) ≤ σ ^ 2 := by
      have hb₀ : (0 : ℝ) < b := by linarith
      have hn₀ : (0 : ℝ) < n := by linarith
      have ha₀ : 0 < a := by linarith
      rw [hP, hw]
      change 8 * (b:ℝ) * (n*a*σ * (lengthScale b n a * σ)) ≤ σ^2
      unfold lengthScale
      field_simp
      exact le_rfl
    have w974735 : ∀ β : v973332 dep,
        ((gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
          (gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
          {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
            P.A + P.Δ - q.1 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈
              Set.Icc P.Δ (2 * P.Δ + 6)} ≤
        Real.exp (1 / (2 * b)) *
          ((gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := fun β => by
      have hk : (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ≤ P.N + 1 := by
        split_ifs
        · exact (Nat.ceil_lt_add_one w595136).le
        · linarith
      have w532320 : 0 ≤ (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by split_ifs <;> positivity
      have hc : P.A - 2 * P.N ≤ P.A - P.Δ - 6 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) := by
        linarith
      have hg₀ := gaussianPDFReal_nonneg 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal 0
      have w783857 := gaussianPDFReal_nonneg 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal
        (P.A - P.Δ - 6 - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0))
      have hj : (1 : ℝ) ≤ (w957165 dep β : ℝ) + 1 := by simp
      have w324147 : 8 * b * (P.A * P.N) ≤
          ((((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal : ℝ) := by
        rw [w920957 β]
        nlinarith [mul_le_mul_of_nonneg_right hj (sq_nonneg σ)]
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (w050437 (w961853 β) (by linarith) (w387729.trans hc))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (w800715 β) (Real.exp_pos _).le)
      refine le_trans ?_ (w447165 (N := P.N) hb1 (by rw [w920957 β]; exact w329077 β)
        (by linarith) (by linarith) w324147)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (w372844 w387729 hc) (by linarith)) ?_
      positivity
    calc _ ≤ ∏ β : v973332 dep, Real.exp (1 / (2 * b)) *
          ((gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} :=
          Finset.prod_le_prod₀ (fun β _ => measureReal_nonneg) fun β _ => w974735 β
      _ = Real.exp (1 / (2 * b)) ^ b * ∏ β : v973332 dep,
          ((gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal).prod
            (gaussianReal 0 (((w957165 dep β : ℝ) + 1) * σ ^ 2).toNNReal)).real
            {q : ℝ × ℝ | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧
              P.Δ + 6 ≤ P.A + P.Δ - q.1 ∧ P.A + P.Δ - q.1 < 2 * P.Δ} := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun β _ => measureReal_nonneg)
          rw [← Real.exp_nat_mul, show (b : ℝ) * (1 / (2 * b)) = 1 / 2 by field_simp]
  · refine (w357961.w560388.w779380.w114978.w725267 (w957165 dep) (by positivity)
      (by rw [hR]; positivity)).trans ?_
    have hsum : ∑ β : v973332 dep, ((w957165 dep β : ℝ) + 1) ≤ b * n := by
      calc ∑ β : v973332 dep, ((w957165 dep β : ℝ) + 1) ≤ ∑ _β : v973332 dep, (n : ℝ) :=
            Finset.sum_le_sum fun β _ => by
              have := β.2
              have := w578199 β.1.1
              exact_mod_cast (show w957165 dep β + 1 ≤ n by simp only [w957165]; omega)
        _ = b * n := by simp [hb]
    rw [hR, div_le_div_iff₀ (by positivity) hσ]
    have : (b : ℝ) * n ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ σ ^ 2 * σ)]

end ErdosWoods.Three.Volume.Two
