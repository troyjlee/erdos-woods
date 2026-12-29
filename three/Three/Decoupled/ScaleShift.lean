import Three.Decoupled.Matched

/-! Uniform Lipschitz dependence of a Gaussian half-line on its scale. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal BigOperators Topology
noncomputable section

namespace ErdosWoods.Three.Decoupled.Hinge
open w357961 w560912 w903466 w919496 w560388 w403962.w683092

variable {L : Type} [w694147 L] {x y w : w560912 L}

private theorem density (z : ℝ) : |z| * gaussianPDFReal 0 1 z ≤ 1 / 4 := by
  have h : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d4])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div, Real.exp_neg]
  rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have ht : (8:ℝ) / 5 ≤ Real.exp (1/2) := by
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [sq (Real.exp _), ← Real.exp_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num]
    linarith only [Real.exp_one_gt_d9]
  have hz : |z| ≤ Real.exp (z^2/2 - 1/2) :=
    le_trans (by nlinarith only [sq_abs z, sq_nonneg (|z|-1)]) (Real.add_one_le_exp _)
  have hz' := mul_le_mul ht hz (abs_nonneg _) (Real.exp_pos _).le
  rw [←Real.exp_add, show 1/2+(z^2/2-1/2) = z^2/2 by ring] at hz'
  linarith only [hz', mul_le_mul_of_nonneg_left h (abs_nonneg z)]

private theorem strip {a b R : ℝ} (hR : 0 ≤ R)
    (h : ∀ z ∈ Ico a b, b-a ≤ R * |z|) :
    (gaussianReal 0 1).real (Ici a) - (gaussianReal 0 1).real (Ici b) ≤ R / 4 := by
  rcases le_or_gt b a with le | lt
  · exact (sub_nonpos.mpr (measureReal_mono (Ici_subset_Ici.mpr le))).trans (by positivity)
  have hp := sub_pos.mpr lt
  have hs : (gaussianReal 0 1).real (Ici a) =
      (gaussianReal 0 1).real (Ico a b) + (gaussianReal 0 1).real (Ici b) := by
    rw [← Ico_union_Ici_eq_Ici lt.le]
    exact measureReal_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  rw [hs,add_sub_cancel_right,measureReal_def,gaussianReal_apply 0 one_ne_zero]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ x in Ico a b, gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a b, ENNReal.ofReal (R / 4 / (b-a)) := by
        refine setLIntegral_mono' measurableSet_Ico fun z hz => ?_
        refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr ?_)
        rw [mul_comm]
        refine (mul_le_mul_of_nonneg_right (h z hz) (gaussianPDFReal_nonneg _ _ _)).trans ?_
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (density z) hR).trans_eq (by ring)
    _ = ENNReal.ofReal (R / 4) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity),
          div_mul_cancel₀ _ hp.ne']

private theorem ratio {a b σ τ R : ℝ} (ha : 0 < σ) (hb : 0 < τ)
    (hR : 0 ≤ R) (ha' : |σ-τ| ≤ R * σ) (hb' : |σ-τ| ≤ R * τ) (eq : a*σ=b*τ) :
    (gaussianReal 0 1).real (Ici a) - (gaussianReal 0 1).real (Ici b) ≤ R / 4 := by
  apply strip hR
  intro z hz
  rcases le_total 0 z with h | h
  · apply le_of_mul_le_mul_right _ hb
    have he : |(b-a)*τ| = |a| * |σ-τ| := by rw [←abs_mul,sub_mul,←eq,mul_sub]
    have h' : 0 ≤ a := nonneg_of_mul_nonneg_left
      (eq.symm ▸ mul_nonneg (h.trans hz.2.le) hb.le) ha
    have le : |a| ≤ |z| := by rw [abs_of_nonneg h',abs_of_nonneg h]; exact hz.1
    rw [mul_right_comm R, mul_comm (R * τ)]
    exact (le_abs_self _).trans (he.trans_le (mul_le_mul le hb' (abs_nonneg _) (abs_nonneg _)))
  · apply le_of_mul_le_mul_right _ ha
    have he : |(b-a)*σ| = |b| * |σ-τ| := by rw [←abs_mul,sub_mul,eq,mul_sub]
    have h' : b ≤ 0 := nonpos_of_mul_nonpos_left
      (eq ▸ mul_nonpos_of_nonpos_of_nonneg (hz.1.trans h) ha.le) hb
    have le : |b| ≤ |z| := by
      rw [abs_of_nonpos h',abs_of_nonpos h]; exact neg_le_neg hz.2.le
    rw [mul_right_comm R, mul_comm (R * σ)]
    exact (le_abs_self _).trans (he.trans_le (mul_le_mul le ha' (abs_nonneg _) (abs_nonneg _)))

theorem tail (x : w560912 L) (hx : v645707 x) (ha : 0 < w225675 x) (b : ℝ) :
    val (x.step b) = (gaussianReal 0 1).real (Ici (b/w225675 x)) := by
  have hv := Real.toNNReal_pos.mpr (sq_pos_of_pos ha)
  rw [w057476 L x _ hv hx,Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq ha.le,w228818]
  congr 1
  ext z
  simp only [mem_ofPred_eq,mem_Ici,div_le_iff₀ ha,mul_comm z]

theorem scale_shift (hx : v645707 x) (hw : v645707 w)
    (ha : 0 < w225675 w) (hb : 0 < w225675 x) (b : ℝ)
    {R : ℝ} (hR : 0 ≤ R) (ha' : dist w x ≤ R * w225675 w) (hb' : dist w x ≤ R * w225675 x) :
    v560712 (x.step b) (x.step (w225675 x * (b/w225675 w))) ≤ R / 4 := by
  have eq := (score_ratio hx hw ha hb (b/w225675 w)).1
  rw [mul_div_cancel₀ _ ha.ne'] at eq
  have h : |w225675 w - w225675 x| ≤ dist w x := abs_dist_sub_le w x 0
  have e : b/w225675 w*w225675 w = b/w225675 x*w225675 x := by field_simp
  rcases le_total b (w225675 x * (b/w225675 w)) with h₁|h₁
  · rw [w640794,w217093 (x.anti h₁),eq,tail x hx hb,tail w hw ha]
    rw [abs_sub_comm] at h
    exact ratio hb ha hR (h.trans hb') (h.trans ha') e.symm
  · rw [w217093 (x.anti h₁),eq,tail x hx hb,tail w hw ha]
    exact ratio ha hb hR (h.trans ha') (h.trans hb') e

end ErdosWoods.Three.Decoupled.Hinge
