import Three.Decoupled.ScaleShift
import Three.Decoupled.Trim

/-!
# Direct Gaussian comparison for fine queries

Charge the score loss at a matched quantile, change scale once, and
integrate the squared error of the arithmetic lift against the exact
Gaussian law of the mesh.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal BigOperators Topology
noncomputable section

namespace ErdosWoods.Three.Decoupled.Hinge
open w357961 w560912 w903466 w919496 w560388 w403962.w683092

variable {L : Type} [w694147 L] {x y w : w560912 L}

private theorem drop (x : w560912 L) (hx : v645707 x) (ha : 0 < w225675 x) (b : ℝ)
    {r : ℝ} (hr : 0 < r) : rel (x.step b) (x.step (b+r)) ≤
      r / (w225675 x * Real.sqrt (2 * Real.pi)) := by
  have hv := Real.toNNReal_pos.mpr (sq_pos_of_pos ha)
  have law := w057476 L x _ hv hx
  rw [Real.coe_toNNReal _ (sq_nonneg _),Real.sqrt_sq ha.le] at law
  rw [rel, inf_eq_right.mpr (x.anti (le_add_of_nonneg_right hr.le)),law,law]
  have h := w628358 (w225675 x) b (b+r) ha
  rw [show b-(b+r) = -r by ring,abs_neg,abs_of_pos hr] at h
  exact (le_abs_self _).trans h

theorem quantile (hm : GaussianMid w x) (hw : v645707 w)
    (ha : 0 < w225675 w) (hb : 999/1000 * w225675 w ≤ w225675 x)
    {ε : ℝ} (hε : 0 < ε) (hd : dist w x ≤ 2657/100000 * ε * w225675 w) (b : ℝ) :
    v560712 (x.step b) (w.step b) ≤ 739 / 10000 * ε := by
  have hp : 0 < w225675 x := lt_of_lt_of_le (by positivity) hb
  let r := 43/1000 * ε * w225675 w
  have hr : 0 < r := by unfold r; positivity
  let a := b/w225675 w
  let c := w225675 x*a
  have he : w225675 w*a=b := mul_div_cancel₀ _ ha.ne'
  have h₁ : rel (x.step (c+r)) (w.step b) ≤ 1642/100000 * ε := by
    have q := matched_loss hm hw ha hp a hr
    rw [he] at q
    apply le_of_mul_le_mul_left _ hr
    apply le_of_mul_le_mul_left _ ha
    refine (q.trans (pow_le_pow_left₀ dist_nonneg hd 2)).trans ?_
    unfold r
    linarith only [mul_nonneg (sq_nonneg ε) (sq_nonneg (w225675 w))]
  have h₂ : rel (x.step c) (x.step (c+r)) ≤ 1718/100000 * ε := by
    refine (drop x hm.1 hp c hr).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have hπ : (2506:ℝ)/1000 ≤ √(2*Real.pi) :=
      Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d4])
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hb hπ (by norm_num) hp.le) hε.le,
      mul_pos ha hε]
  have h₃ : v560712 (x.step b) (x.step c) ≤ (266/10000 * ε) / 4 := by
    refine scale_shift hm.1 hw ha hp b (by positivity) (hd.trans ?_) (hd.trans ?_)
    · linarith only [mul_pos hε ha]
    · linarith only [mul_le_mul_of_nonneg_left hb hε.le,mul_pos hε ha]
  have e := (score_ratio hm.1 hw ha hp a).1
  rw [he] at e
  have lo := (w668624 _ _ _).trans (add_le_add h₂ h₁)
  refine (w654087 _ (x.step c) _).trans ?_
  have heq : val (x.step c) = val (w.step b) := e
  rw [w189959 (x.step c)]
  linarith only [lo,h₃,w557622 (x.step c) (w.step b),heq,hε]

theorem direct_budget {r c : ℝ} (hr : 0 < r) (hm : GaussianMid w x) (hw : v645707 w)
    (ha : 0 < w225675 w) {ε : ℝ} (hε : 0 < ε) (h₀ : ε ≤ 1/100)
    (hd : dist w x ≤ 2657/100000 * ε * w225675 w)
    {d e : ℝ} (hd₀ : 0 < d) (hden : 1534/1000*d ≤ w225675 w * √(2 * Real.pi))
    (hy : dist y x ≤ e) (herr : (e / (r*d*ε)) ^ 2 ≤ c * ε)
    (b : ℝ) : v560712 (y.step b) (w.step b) ≤ (739 / 10000 + 874 / 1000 * r + c) * ε := by
  have hb : 999/1000 * w225675 w ≤ w225675 x := by
    have hh : |w225675 w - w225675 x| ≤ dist w x := abs_dist_sub_le w x 0
    linarith only [(le_abs_self _).trans (hh.trans hd),mul_le_mul_of_nonneg_right h₀ ha.le,ha]
  have hp : 0 < w225675 x := lt_of_lt_of_le (by positivity) hb
  have den : 1531/1000*d ≤ w225675 x * √(2 * Real.pi) := by
    linarith only [hden, hd₀, mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (2*Real.pi))]
  have h : ∀ a : ℝ, ∀ t : ℝ, 0 < t →
      rel (x.step a) (x.step (a+t)) ≤ t/(1531/1000*d) := fun a t ht =>
    (drop x hm.1 hp a ht).trans (div_le_div_of_nonneg_left ht.le (by positivity) den)
  have hδ : 0 < r*d*ε := by positivity
  have cost := crossingWindow x y (b:=b) (D:=v560712 (y.step b) (x.step b))
    (B:=0) (U:=2/(1531/1000*d)) hδ hy
  refine (w654087 _ (x.step b) _).trans (le_trans (add_le_add (cost ?_) (quantile hm hw ha hb hε hd b)) ?_)
  · intro t ht
    have g := h (b-t) t ht
    rw [sub_add_cancel] at g
    have f := (w668624 (y.step b) (x.step (b-t)) _).trans (add_le_add le_rfl g)
    have j := (w668624 _ (x.step (b+t)) (y.step b)).trans (add_le_add (h b t ht) le_rfl)
    rw [w189959]
    exact (add_le_add f j).trans_eq (by ring)
  · rw [show 2/(1531/1000*d) * (668664/1000000 * (r*d*ε)) =
      2/(1531/1000) * (668664/1000000 * (r*ε)) by field_simp]
    linarith only [herr,mul_pos hr hε]

end ErdosWoods.Three.Decoupled.Hinge
