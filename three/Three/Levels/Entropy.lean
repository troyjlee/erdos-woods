import Three.Levels.Powers
import P.M13860

/-!
# Entropy error in the elementary lift

The trace and entropy parts of P.M13860 only require t^52 ≤ J and
log J ≤ t. Here we derive them directly from the scales of §11.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

open private w028649 from P.M13860

theorem trace_entropy {n : ℕ} (S : w361980 d n) {J t : ℝ}
    (hS : Budget S 40 J t) (h : Residue.Sonata J t) (hn : 11 * (n:ℝ) + 20 ≤ t) :
    S.w675907 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.w565653 p ≤ S.lam / t ^ 6 := by
  have w632629 := h.Jpos.le
  have ht : (20:ℝ) ≤ t := le_trans (by norm_num) h.huge
  have w038255 := h.one
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (h.one.trans h.tJ) (by norm_num)
  have w976717 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w493113 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w225075 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have w011952 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have hR : (S.w128037 : ℝ) ≤ w ^ 6 := by
    rw [hS.w128037, ← w493113]; exact Nat.floor_le (by positivity)
  constructor
  ·
    rw [w361980.w675907, hS.η, w225075, ← w976717]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.w128037 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [w011952] at hp
    have hwt : 32 * t ^ 16 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 16) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 16) ^ 3 = 32768 * t ^ 48 := by ring
          _ ≤ t ^ 4 * t ^ 48 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 52 := by ring
          _ ≤ J := (pow_le_pow_right₀ w038255 (by norm_num)).trans h.height
          _ = (w ^ 8) ^ 3 := by rw [← w976717]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have w562518 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 16) w038255]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have w190203 : 0 < q := by positivity
    have w423175 : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have w768266 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← w976717]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans w423175⟩ ⟨w190203.le, w423175⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := w028649 (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) w768266).trans h.logJ
    have hsum : Real.binEntropy p + p * (n * S.w768481) ≤ (1 / (4 * t ^ 7)) ^ 2 := by
      rw [hS.w768481]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have w147913 : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 7)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 7)) ^ 2 = 1 / (16 * t ^ 14) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 14) = 32 * t ^ 16 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left w147913 w190203.le]
    rw [w361980.w565653,hS.raw]
    calc 4 * (t * (S.lam : ℝ)) * √(Real.binEntropy p + p * (n * S.w768481))
        ≤ 4 * (t * S.lam) * (1 / (4 * t ^ 7)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end ErdosWoods.Three.Levels
