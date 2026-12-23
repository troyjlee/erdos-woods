import P.M70656
import Three.MeanScale.Mean

/-! # Choosing levels in a shorter averaging interval

Adapted from P.M70656. The interval and the error have scale
2Λ / (Q⁴ √Q). Their product gives four units at exponent nine.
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

theorem average (a : v235887 K dep τ) (h : K.w919035)
    (w : w536022 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ)
    (hx : K.w876224 a.frame w x (K.w717789 60) 100 1) (hn : w225675 x.w219048 ≤ K.Q * K.w014017)
    (hD : w620020.w680012 d a.q a.Λ x ≤ 2 * K.w717789 9 * K.w014017 * K.J) :
    ∃ l : ℤ, b ≤ l ∧ l ≤ b + 3 * width K ∧
      -(2 * width K * K.J) ≤ w620020.w653858 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w546358, hComp⟩ :=
    v288354.w819794 w776761 w464206 w982958.w485728
  obtain ⟨w649543, hL2, w445726, w072143⟩ := ceiling h
  set L : ℕ := ⌈2*width K⌉₊
  obtain ⟨hfin, w833458, w252782⟩ := hx.1
  obtain ⟨hrf, w573582, w288570, hrn, -, c, hc1, w009678, w469651⟩ :=
    w620020.w805959.w299195 A d a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.w907786 hfin w833458 w445726
  set r := w875043.w433116 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.w113098 2 r :=
    ⟨hrf, w573582.mono (by omega), by push_cast at w252782 ⊢; linarith [h.w578368]⟩
  have w305054 : v288354.w836350 K.level a.frame r (K.w717789 60) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine w546358 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (w875043.w493508 _ _) (w875043.w926925 _ _) (hx.w130928 h)) le_rfl ?_ ?_
    · push_cast; linarith [h.w987722.1]
    · push_cast; nlinarith [h.w837146, h.w429866 10]
  have htop := a.top r _ (hr.w921159 h
    (le_trans (by norm_num) (h.w118401.trans (Nat.le_self_pow (by norm_num) _))))
    (h.w978070 60).le w305054
  have w513829 := h.w705503
  have w605702 := h.w416030
  have hP : 0 ≤ K.w014017 * K.J := by positivity
  have w089285 : K.Q * K.w717789 10 = K.w717789 9 := h.w716782 9
  have w861758 := h.w257874 (a := 11) (i := 49) (j := 60) rfl
  have t1 : K.w717789 10 * K.J * w225675 r.w219048 ≤ K.w717789 9 * (K.w014017 * K.J) :=
    calc K.w717789 10 * K.J * w225675 r.w219048 ≤ K.w717789 10 * K.J * (K.Q * K.w014017) := by
          gcongr
          · exact mul_nonneg (h.w978070 10).le w513829.le
          · exact hrn.trans hn
      _ = K.w717789 9 * (K.w014017 * K.J) := by rw [← w089285]; ring
  have t2 : (K.Q : ℝ) ^ 11 * K.w014017 * K.J * K.w717789 60 =
      K.w717789 49 * (K.w014017 * K.J) := by
    rw [← w861758]; ring
  have w823203 : K.w717789 40 * K.J ≤ K.w717789 40 * (K.w014017 * K.J) := by
    nlinarith [mul_le_mul_of_nonneg_left w605702 (mul_nonneg (h.w978070 40).le w513829.le)]
  have w748634 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 49 by norm_num)) hP
  have w874698 := mul_le_mul_of_nonneg_right (h.w057182 (show 9 < 40 by norm_num)) hP
  refine ⟨c, ?_, ?_, ?_⟩
  · have : (⌊b⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith [Int.lt_floor_add_one b]
  · have : (c : ℝ) ≤ ⌊b⌋ + L := by exact_mod_cast w009678
    linarith [Int.floor_le b]
  · by_contra hlt
    push Not at hlt
    have w262360 : (0 : ℝ) < L := by exact_mod_cast w445726
    have h1 : (L : ℝ) * w620020.w653858 d a.q a.Λ (x.step c) ≤
        -(4 * K.w717789 9 * (K.w014017 * K.J)) :=
      calc
        _ ≤ L * -(2 * width K * K.J) := mul_le_mul_of_nonneg_left hlt.le w262360.le
        _ ≤ 2 * width K * -(2 * width K * K.J) := by
          apply mul_le_mul_of_nonpos_right w649543
          have := pos h
          exact neg_nonpos.mpr (by positivity)
        _ = -(4 * (width K * width K) * (K.J)) := by ring
        _ = _ := by rw [square]; ring
    unfold w620020.w680012 at htop hD w469651
    linarith [mul_pos (h.w978070 9) (mul_pos h.w355061 w513829)]

#print axioms average
end ErdosWoods.Three.MeanScale
