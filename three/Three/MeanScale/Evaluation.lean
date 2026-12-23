import Three.MeanScale.Mean
import P.M86149

/-!
# The accuracy of a row at fractional precision

For w ≤ Q, the square root of w (Q⁻²² + Q⁻⁶⁰) is at most
2 / (Q¹⁰ √Q). This keeps the half power discarded in P.M86149.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.MeanScale
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
open w403962.w816080.v235887
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {a : v235887 K dep τ}
open w403962.w816080.v235887.v295377
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
variable (V : a.v295377)

open private w824376 from P.M86149

def radius (q : ℕ) : ℝ := 2 * (1 / ((q:ℝ)^4 * Real.sqrt q)) / (q:ℝ)^6

theorem radius_pos (h : K.w919035) : 0 < radius K.Q :=
  by have := h.w955518; unfold radius; positivity

theorem radius_prod (h : K.w919035) :
    K.normRate * K.w014017 * radius K.Q = 2*width K := by
  have := h.w955518
  rw [radius,width,unitError,w444176.normRate];field_simp

theorem row_bound (h : K.w919035) {w : ℝ} (hw : w ≤ K.Q) :
    w * (1 / (K.Q:ℝ)^22 + 1 / (K.Q:ℝ)^60) ≤ (radius K.Q)^2 := by
  have q := h.w955518
  have p : 1 / (K.Q:ℝ)^60 ≤ 1 / (K.Q:ℝ)^22 :=
    one_div_le_one_div_of_le (h.w108856 _) (h.w360916 (by decide))
  have sq : (radius K.Q)^2 = 4 / (K.Q:ℝ)^21 := by
    rw [radius,div_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt q.le]
    field_simp
    ring
  rw [sq]
  apply le_trans (b := (K.Q:ℝ)*(4/(K.Q:ℝ)^22))
  · refine mul_le_mul hw ?_ (by positivity) q.le
    linarith only [p,show (0:ℝ) ≤ 1/(K.Q:ℝ)^22 by positivity,
      show 4/(K.Q:ℝ)^22 = 4*(1/(K.Q:ℝ)^22) by ring]
  exact le_of_eq (by field_simp)

theorem evaluate (h : K.w919035) (hs : w554842 K dep τ) (x : w689164 (G.v995607 dep (ι → ℤ)))
    (hx : x.v783589 a.w736792) (hw : w756867 x ≤ K.Q) :
    A.v968609 (x.eval V.w130487) ∧ -d.deg (x.eval V.w130487) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, v288354.w836350 K.level a.frame ((N : ℝ≥0) • w560912.v777704 (x.eval V.w130487))
        (N * radius K.Q) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.w811410 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((w756867 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨w601594, w795580, B, hB, w892596⟩ := v235887.w122264.eval h hs V.w130487 V.w652067 _ _ x
    (hx.mono fun i hi => (V.w379186 h hs i hi).1) hc
  have hfix := a.w208569 V.w652067 x fun i =>
    a.w172871 i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨w601594, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.w837146), fun P hP w982678 E hE => ?_⟩⟩
  · nlinarith [h.w578368]
  obtain ⟨w158248, hd⟩ := w892596 P hP w982678
  refine ⟨(N : ℝ≥0) • w560912.v777704 (x.eval fun i => V.w652067 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).v481252 g _ = _
    rw [w058570.w527087, w824376 _ g (hfix P hP w158248 E hE.1 g hg)]
  · rw [v746865.w817772, w903466.v039638, v746865.w006805, NNReal.coe_natCast]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (radius_pos h).le two_ne_zero).1 ?_
    rw [w560912.w047084.w403311]
    exact (hd E hE).trans (row_bound h (by exact_mod_cast hw))

#print axioms evaluate
end ErdosWoods.Three.MeanScale
