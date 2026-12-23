import Three.MeanScale.FineChoice
import Three.MeanScale.Evaluation
import P.M11911

/-! # Upper and lower slopes in a window of width Λ / (2^96 Q⁴ √Q) -/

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

open private w197417 w637068 w606554 w936512 from P.M11911

theorem upper (h : K.w919035) (hs : w554842 K dep τ) (z : ι → ℤ)
    (x : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (hx : x.v783589 a.w736792)
    (hw : w756867 x ≤ K.Q) : a.w653858 z (x.eval V.w130487) ≤ 3 * width K * K.J := by
  obtain ⟨w601594, w795580, w305054⟩ := evaluate V h hs x hx hw
  set T := x.eval V.w130487
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • w560912.v777704 T
  have hy : K.w410513 y := (w444176.w342079 h 1 w601594 w795580 h.w886673
    ((w444176.w434151 h).mono h zero_le_one)).1
  have w800729 : v288354.w836350 K.level a.frame (g⁻¹ • y) (radius K.Q) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine w131692 K.level a.w024166.1 (a.w299417 z hz) ?_
    refine v288354.w348231 w464206 K.level a.frame y _ _ _ _ _ _ (w305054 1)
      (by norm_num) (by linarith [h.w987722.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.w360916 (by norm_num)) h.w837146
  have htop := a.top _ _ (hy.smul h g⁻¹) (radius_pos h).le w800729
  have hΛ : (A.pl a.q).w907786 (g • a.Λ) = 0 := (A.w713460 a.q g a.Λ).1.trans a.w907786
  have w637352 := (w620020.w805959.w096544 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.tow058570.v481252 g (g⁻¹ • y) = y from smul_inv_smul g y,
    (w620020.w805959.w502595 A d a.q _ hΛ).1] at w637352
  have hn : w225675 (g⁻¹ • y).w219048 ≤ 1 := by
    rw [w444176.w969131 g⁻¹ hy.1, w560912.w500733, w889675]
    simpa using w197417 A a.q T
  have w513829 := h.w705503
  have e₁ : K.tight 10 * K.J * w225675 (g⁻¹ • y).w219048 ≤ K.tight 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.tight_pos 10) w513829).le hn
  have e₂ : K.normRate * K.w014017 * K.J * radius K.Q = 2 * width K * K.J := by
    rw [←radius_prod h]; ring
  have e₃ : K.tight 10 + 2 * width K + K.w717789 40 ≤ 3 * width K := by
    linarith only [larger h, pos h, h.tight_le 10, h.w057182 (by decide : 5 < 10), h.w057182 (by decide : 5 < 40)]
  have e₄ := mul_le_mul_of_nonneg_right e₃ w513829.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at w637352
  change w620020.w653858 d a.q (g • a.Λ) T ≤ _
  linarith

theorem lower (fine : Accurate V) (h : K.w919035) (hs : w554842 K dep τ)
    (z : ι → ℤ) (x : G.v995607 dep (ι → ℤ)) (hz : a.v732368 z) (hx : a.w736792 x)
    (w869464 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ w874569 K a.q a.w734448 x.y)) :
    -(3 * width K * K.J) ≤ a.w653858 z (V.w130487 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have w985800 : -(2 * width K * K.J) ≤ w620020.w653858 d a.q a.Λ T₀ := fine.slope _ _ _
      hW.1
  have w824459 : a.v732368 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have w313712 : ∀ T, w620020.w861925 A (a.move 0) T = T := fun T => by
    rw [a.w903153]
    exact A.act.one Unit T
  have w592256 := V.w449551 h hs
  have w404670 := w592256 (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.w299417 0 w824459)
  simp only [w313712] at w404670
  have hinv : ∀ g : w354531, w620020.w653858 d a.q (g • a.Λ) (w620020.w861925 A g T₀) =
      w620020.w653858 d a.q a.Λ T₀ :=
    fun g => (w620020.w805959.w096544 A d a.q g a.Λ).2.1 T₀ w404670.1.1
  have w795580 : ∀ g : w354531, d.deg (w620020.w861925 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ w404670.1.1
  have w513829 := h.w705503
  have small : 2 * K.w717789 5 ≤ width K := by
    have hroot : 2 * (Real.sqrt (K.Q:ℝ) * 79228162514264337593543950336) ≤ K.Q := by
      have hi : 2 * 79228162514264337593543950336 ≤ Real.sqrt (K.Q:ℝ) := by
        apply Real.le_sqrt_of_sq_le
        exact_mod_cast (show (2 * 79228162514264337593543950336)^2 ≤ K.Q from le_trans (by decide) h.savingQ)
      calc
        _ = (2 * 79228162514264337593543950336) * Real.sqrt (K.Q:ℝ) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)).trans_eq
          ((sq _).symm.trans (Real.sq_sqrt h.w955518.le))
    have := h.w955518
    rw [scaled, le_div_iff₀ (by positivity), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hroot (h.w978070 _).le).trans_eq (h.w716782 4)
  have hsum : 2*width K + K.w717789 5 + K.w717789 10 ≤ 3*width K := by
    linarith only [small,h.w216088 (i:=5) (j:=10) (by decide)]
  have w721790 := mul_le_mul_of_nonneg_right hsum w513829.le
  have h5 := mul_pos (h.w978070 5) w513829
  have w754179 := mul_pos (h.w978070 10) w513829
  change -(3 * width K * K.J) ≤ w620020.w653858 d a.q (a.move z • a.Λ)
      (w620020.w861925 A (a.move x.y) T₀)
  rcases w869464 with hy | ⟨hy, hst⟩ | ⟨w333658, w387345⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, w313712]
    have hd := w936512 h hs ((w592256 (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.w299417 z hz)).2 hst) (w404670.2 hst)
    have hc := w637068 d ((A.w713460 a.q (a.move z) a.Λ).1.trans a.w907786)
      (w795580 (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) v887503.o = dist a.Λ v887503.o := by
      calc dist (a.move z • a.Λ) v887503.o
          = dist (a.move z • a.Λ) (a.move z • (v887503.o : A.X a.q)) := by
            rw [(A.w713460 a.q (a.move z) v887503.o).2]
        _ = dist a.Λ v887503.o := dist_smul _ _ _
    have hm := w606554 h hd (r := dist (a.move z • a.Λ) v887503.o) dist_nonneg
      (by rw [hdist]; exact a.w994276)
    linarith
  · rw [w333658, a.w903153, one_smul]
    obtain ⟨g, w572354, hoff⟩ := a.small x.y w387345
    have hd := w936512 h hs (w592256 g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (w592256 (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.w299417 x.y hxa)).1
    have hc := w637068 d a.w907786 ((w795580 (a.move x.y)).trans (w795580 g).symm)
    have hm := w606554 h hd (r := dist a.Λ v887503.o) dist_nonneg a.w994276
    have w399197 := (abs_le.1 ((w620020.w805959.lipschitz A d a.q a.Λ (g • a.Λ) a.w907786
      ((A.w713460 a.q g a.Λ).1.trans a.w907786)).1 (w620020.w861925 A g T₀))).1
    rw [hinv, dist_comm] at w399197
    linarith

end ErdosWoods.Three.MeanScale
