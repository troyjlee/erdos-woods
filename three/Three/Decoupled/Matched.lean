import Three.Decoupled.Hinge
import Three.Residue.Exposed

/-!
# A quadratic estimate for loss at matched Gaussian quantiles

At any quantile the three masses coincide. The optimized scores are
therefore proportional to standard deviation, and midpoint exposure
bounds each score deficit by the defect of the triangle inequality.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal BigOperators Topology
noncomputable section

namespace ErdosWoods.Three.Decoupled.Hinge
open w357961 w560912 w903466 w919496 w560388

variable {L : Type} [w694147 L] {x y w : w560912 L}

theorem score_ratio (hx : v645707 x) (hw : v645707 w)
    (ha : 0 < w225675 w) (hb : 0 < w225675 x) (b : ℝ) :
    val (x.step (w225675 x*b)) = val (w.step (w225675 w*b)) ∧
    w225675 w * w530770 (v777704 (x.step (w225675 x*b))) x =
    w225675 x * w530770 (v777704 (w.step (w225675 w*b))) w := by
  let r := (w225675 x / w225675 w).toNNReal
  have h : (r:ℝ)*w225675 w = w225675 x := by
    rw [show (r:ℝ) = w225675 x / w225675 w from Real.coe_toNNReal _ (by positivity)]
    field_simp
  have hp : 0 < (r:ℝ) := pos_of_mul_pos_left (h.symm ▸ hb) ha.le
  have hn : r ≠ 0 := ne_of_gt (by exact_mod_cast hp)
  unfold v645707 at hw hx
  have law : (r • w).v008408 = x.v008408 := by
    rw [w946504,hw,hx, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ (sq_nonneg _),←mul_pow,h]
  have valEq (t : ℝ) : val (x.step t) = val ((r • w).step t) := by
    rw [←w212221,←w212221,law]
  have scoreEq (t : ℝ) : w530770 (v777704 (x.step t)) x =
      w530770 (v777704 ((r • w).step t)) (r • w) := by
    rw [w881173,w881173]
    congr 1
    funext a
    rw [← x.anti.map_sup, ← (r • w).anti.map_sup,valEq,valEq]
  have hs : (r•w).step (w225675 x*b) = w.step (w225675 w*b) := by
    rw [w927538 hn]
    congr 1
    rw [div_eq_iff hp.ne']
    linarith only [congrArg (fun z => z*b) h]
  refine ⟨(valEq _).trans (congrArg val hs), ?_⟩
  rw [scoreEq,hs,w659468]
  linarith only [congrArg (fun z => z * w530770 (v777704 (w.step (w225675 w*b))) w) h]

private theorem upper (hy : v645707 y) (hw : v645707 w) (ha : 0 < w225675 w) (b : ℝ) :
    w225675 w * w530770 (v777704 (w.step (w225675 w*b))) y ≤
    w225675 y * w530770 (v777704 (w.step (w225675 w*b))) w := by
  rcases eq_or_lt_of_le (w603083 y) with h | h
  · rw [w196176.mp h.symm]; simp
  obtain ⟨e,eq⟩ := score_ratio hy hw ha h b
  rw [←eq]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have q := score_max y (w.step (w225675 w*b)) (w225675 y*b)
  rw [e] at q
  linarith only [q]

theorem matched_loss (hm : GaussianMid w x) (hw : v645707 w)
    (ha : 0 < w225675 w) (hb : 0 < w225675 x) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    w225675 w * (r * rel (x.step (w225675 x*b + r)) (w.step (w225675 w*b))) ≤ dist w x ^ 2 := by
  obtain ⟨hx,y,hy,hm⟩ := hm
  obtain ⟨e,eq⟩ := score_ratio hx hw ha hb b
  have q := score_margin x (w.step (w225675 w*b)) (w225675 x*b) hr
  rw [e] at q
  refine (mul_le_mul_of_nonneg_left q ha.le).trans (le_trans ?_ (margin hm))
  have hpos : 0 ≤ w225675 x + w225675 y - 2*w225675 w := by
    have h := w909958 x y
    rw [hm,w889675, NNReal.coe_ofNat] at h
    have h' := (le_abs_self _).trans (w248048 x y)
    apply sub_nonneg.mpr
    exact le_of_sq_le_sq (by linarith only [h,h']) (add_nonneg hb.le (w603083 _))
  let T := w.step (w225675 w*b)
  have ht : w225675 (v777704 T) ≤ 1 := by
    refine le_of_sq_le_sq ?_ one_pos.le
    rw [w626534,one_pow,show T = _ from rfl, ←w212221,show w.v008408 = _ from hw]
    exact measureReal_le_one
  have sc : w530770 (v777704 T) w ≤ w225675 w :=
    (le_abs_self _).trans ((w248048 _ _).trans (mul_le_of_le_one_left ha.le ht))
  have h := mul_le_mul_of_nonneg_left sc hpos
  have id := congrArg (fun z => w225675 w * z) (midpoint hm (w225675 w*b))
  unfold T at h
  linarith only [h,id,eq,upper hy hw ha b]

end ErdosWoods.Three.Decoupled.Hinge
