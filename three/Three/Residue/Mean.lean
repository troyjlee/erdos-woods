import Three.Residue.Sampling

/-!
# Rounded ordered sampling

Normalize all inputs by the **final** length. By positive
homogeneity this does not move any parenthesis of the ordered sum.
Every partial sum has range at most the original range plus the
total error. This gives the needed estimate without assuming that
box addition is associative.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

private theorem sum_scale {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
    (u : ℕ → X) (n : ℕ) (c : ℝ≥0) :
    w080701.w502595 (fun i => c • u i) n = c • w080701.w502595 u n := by
  induction n with
  | zero => simp [w080701.w502595]
  | succ n ih => rw [w080701.w502595, w080701.w502595, w658576, ih]

namespace Window
variable [v080436] {s : Sc} (h : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include h hA

theorem ordered {W : ℝ} (lo : 2 ≤ W) (hi : W ≤ width s) (u : ℕ → A.M.F) (N : ℕ) {R B : ℝ}
    (hr : 0 ≤ R) (hb : 0 ≤ B)
    (hu : ∀ i < N, IsRat d (u i) R B)
    (hw : N * (R + radius s) ≤ 2 * W)
    (hc : N * (B + fee s W) ≤ 3 * s.J ^ 2) :
    ∃ w, IsRat d w (N * (R + radius s)) (N * (B + fee s W)) ∧
      dist w (w080701.w502595 u N) ≤ N * radius s ∧
      w953472 (N * s.w109547 7) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 w) (w080701.w502595 (fun i => A.w420401 p.1 (u i)) N) ≤
          N * radius s := by
  have hrp := h.radius_pos
  have hcp : 0 ≤ fee s W := mul_nonneg (by linarith only [lo]) (pow_nonneg h.pos.le _)
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.v665726 hA, by simp [w080701.w502595], .v586705 (by simp) fun p => ?_⟩
    simpa [w080701.w502595] using w196176.1 ((w194888 (A := A) p.1 0).2.trans w986523)
  | succ N ih =>
    rw [Nat.cast_succ] at hw hc
    have hw' : N * (R + radius s) ≤ 2 * W := by linarith only [hw, hrp, hr]
    have hc' : N * (B + fee s W) ≤ 3 * s.J ^ 2 := by linarith only [hc, hcp, hb]
    have hw₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (add_nonneg hr hrp.le)
    have hc₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (add_nonneg hb hcp)
    obtain ⟨w, rat, w305471, w072617⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hw' hc'
    obtain ⟨w', w617307, w040689, w755528⟩ :=
      h.roundedAt hA lo hi rat (hu N N.lt_succ_self) hw' (by linarith only [hw,hw₀,hrp]) hc'
        (by linarith only [hc,hc₀,hcp])
    simp only [w080701.w502595, Nat.cast_succ]
    refine ⟨w', w617307.mono (by linarith only) (by linarith only), ?_, (w072617.v873474 w755528).mono (by linarith) fun p hp => ?_⟩
    · have := w933315 w (u N) (w080701.w502595 u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (w080701.w502595 u N ⊞₂ u N)]
    · have := w933315 (A.w420401 p.1 w) (A.w420401 p.1 (u N)) (w080701.w502595 (fun i => A.w420401 p.1 (u i)) N) (A.w420401 p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.w420401 p.1 w') (A.w420401 p.1 w ⊞₂ A.w420401 p.1 (u N))
        (w080701.w502595 (fun i => A.w420401 p.1 (u i)) N ⊞₂ A.w420401 p.1 (u N))]

theorem sample {W C : ℝ} (lo : 2 ≤ W) (hi : W ≤ width s)
    (pay : (samples s : ℝ) * fee s W ≤ C) (u : ℕ → A.M.F) {R B : ℝ}
    (hu : ∀ i < samples s, IsRat d (u i) R B)
    (hw : R ≤ W) (hc : B ≤ 2 * s.J ^ 2) :
    ∃ w, IsRat d w (R + 1) (B + C) ∧
      dist w (w114542 u (samples s)) ≤ dust s ∧
      w953472 (dust s) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 w) (w114542 (fun i => A.w420401 p.1 (u i)) (samples s)) ≤
          dust s := by
  let a : ℝ≥0 := (samples s : ℝ≥0)⁻¹
  have lp := h.positive
  have ar := NNReal.coe_nonneg a
  have h0 := hu 0 h.count
  have r0 := h0.range.v827238 (w280452 A)
  have b0 := (d.w285291 h0.fin).trans h0.ht
  have cancel : ∀ x y : ℝ, samples s * (a * x + y) = x + samples s * y := fun x y => by
    rw [mul_add, show (a:ℝ) = (samples s : ℝ)⁻¹ by simp [a],
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h.count.ne')]
  have r := h.radius_sample.trans h.dust_one
  have c : (samples s : ℝ) * fee s W ≤ s.J ^ 2 :=
    (mul_le_mul_of_nonneg_left (h.fee_le hi) (Nat.cast_nonneg _)).trans
      (h.charge_sample.trans h.credit_quad)
  have rw0 : W ≥ 1 := by linarith only [lo]
  have c0 : s.J ≤ s.J ^ 2 := le_self_pow₀ (by linarith only [h.large]) two_ne_zero
  obtain ⟨w, rat, near, good⟩ := h.ordered hA lo hi (fun i => a • u i) (samples s)
    (mul_nonneg ar r0) (mul_nonneg ar b0) (fun i hi => (hu i hi).smul hA a)
    (by rw [cancel]; linarith only [hw,r,rw0]) (by rw [cancel]; linarith only [hc,c,c0])
  rw [sum_scale] at near
  refine ⟨w, rat.mono (by rw [cancel]; linarith only [r])
    (by rw [cancel]; linarith only [pay]), near.trans h.radius_sample,
    good.mono h.bad_sample fun p hp => ?_⟩
  simp only [v746865.w817772, sum_scale] at hp
  exact hp.trans h.radius_sample

end Window
end ErdosWoods.Three.Residue
