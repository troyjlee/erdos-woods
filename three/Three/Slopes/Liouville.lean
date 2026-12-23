import Three.Slopes.Matrix
import P.M99090

/-!
# The Liouville comparison

In the proof of P.M99090 both the join and the meet use the estimate
4 D₄J. With the level error 2 D₄J and the terms of orders ten and sixty,
the total is at most 11 D₄J.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Slopes
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
open w403962 w403962.w816080 w403962.w816080.v235887 w403962.w816080.v235887.v295377

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

open private w227047 w209821 from P.M99090

private theorem liouville_errors (h : K.w919035) :
    4 + 2 * (4 * K.w717789 4 * K.J) + 2 * (K.w717789 10 * K.J) + K.w717789 10 * K.J +
      K.J * (2 * K.w717789 33 + 1 + 2 * K.w717789 10) + 2 * K.w717789 4 * K.J ≤
        11 * K.w717789 4 * K.J := by
  have hJ := h.w388164
  have hD := h.w823120 (i := 33) (by decide)
  have hsum : 10 * K.w717789 4 + 5 * K.w717789 10 + 7 * K.w717789 33 ≤
      11 * K.w717789 4 := by
    linarith only [h.w057182 (i := 4) (j := 10) (by decide),
      h.w057182 (i := 10) (j := 33) (by decide), h.w978070 33]
  nlinarith only [mul_le_mul_of_nonneg_right hsum h.w705503.le, hJ,
    mul_nonneg (sub_nonneg.2 hD) h.w705503.le]

theorem liouville (h : K.w919035) (hs : w554842 K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (w040236 : a.w655499 ω)
    (hω : ∀ l, ω l ≤ 1) (w732723 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.v783589 a.w736792)
    (hx' : x'.v783589 a.w736792) (hw : w756867 x + w756867 x' ≤ K.Q)
    (w085086 : ∀ β, x.eval V.w130487 ≤ V.w130487 ⟨0, 0, Pi.single β 1, 0⟩)
    (w562577 : (x.eval V.w130487 ⊔ x'.eval V.w130487) ⊓
      V.w130487 ⟨0, 0, fun β => ω (G.w036615.v153197 β), γ⟩ ≤ x'.eval V.w130487) :
    w620020.w695190 A a.q (x.eval V.w130487) (x'.eval V.w130487) ≤
      γ * K.w338779 * K.J * w919496.rel (x.eval V.w130487) (x'.eval V.w130487) -
        a.w653858 z (x.eval V.w130487) - a.w653858 0 (x'.eval V.w130487) +
        11 * K.w717789 4 * K.J := by
  obtain ⟨p, w680294, w500177, w817501⟩ := w040236
  set S := x.eval V.w130487
  set T := x'.eval V.w130487
  set c : w036615 dep → ℝ≥0 := fun β => ω (G.w036615.v153197 β)
  have w513829 : 0 ≤ K.J := h.w705503.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.w351147 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1.mono h (h.radius_le 33) le_rfl le_rfl
  set y := V.rep 0 c
  have hS : A.v968609 S := (V.w151701 h hs x hx (le_of_add_le_left hw)).1
  have hT : A.v968609 T := (V.w151701 h hs x' hx' (le_of_add_le_right hw)).1
  have w800715 : ∀ U, w620020.w653858 d a.q a.Λ U + K.J * w530770 (w560912.v777704 U).w219048 y.w219048 - K.w717789
      10 * K.J ≤
      w620020.w653858 d a.q p U := by
    intro U
    have w815496 := (w500177 _ (hrep.mono h (h.w216088 (by norm_num)) (by norm_num)
      (h.w037240 10))).2 (w560912.v777704 U)
    have hΛ := (w620020.w805959.w502595 A d a.q a.Λ a.w907786).1 U 1
    have hp := (w620020.w805959.w502595 A d a.q p w680294).1 U 1
    simp only [w620020.w680012, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (w209821 A a.q U)
      (mul_nonneg (h.tight_pos 10).le w513829)
    have relax := mul_le_mul_of_nonneg_right (h.tight_le 10) w513829
    linarith
  have w974735 : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      w620020.w653858 d a.q p U ≤ K.J * w530770 (w560912.v777704 U).w219048 y.w219048 + 4 * K.w717789 4 * K.J := by
    rintro U (rfl | rfl)
    · exact matrix V h hs ω p (x ⊔ x') hω w680294 w500177 ⟨hx, hx'⟩ hw
    · exact matrix V h hs ω p (x ⊓ x') hω w680294 w500177 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.w717789 33 + 1 := by
    have w621592 := (hrep.smul h (a.move z) a.w024166.1).w606910 h (a.w299417 z hz)
    have hframe : K.w876224 a.frame (G.wt dep 0 c) (a.move z • y) (K.w717789 33) 99 1 := by
      have := (w444176.w067947 (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.w717789 33) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have w887369 := (w444176.w977628 h (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
      (w525460 h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.w811410 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.w890664 h w887369 hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have w754708 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.w130487 ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [w130487, a.w903153]
      exact A.act.one Unit _
    rw [← e]
    exact w562577
  have hIB := w403962.w816080.w443944 d hS hT w680294 w513829 w754708 (hsub _ w085086) w974735 w800715
    (w817501 z hz w732723)
  obtain ⟨hr0, hr1⟩ := w227047 A a.q S T
  have w358223 : a.w653858 0 T = w620020.w653858 d a.q a.Λ T :=
      by simp [w653858, a.w903153]
  have w658518 : a.w653858 z S = w620020.w653858 d a.q (a.move z • a.Λ) S := rfl
  have w378092 := (V.w281947 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * w919496.rel S T ≤
      γ * K.w338779 * K.J * w919496.rel S T + 2 * K.w717789 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w378092 w513829) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.w978070 4).le) w513829) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) w513829
  rw [w358223, w658518]
  linarith [liouville_errors h, hIB]

end ErdosWoods.Three.Slopes
