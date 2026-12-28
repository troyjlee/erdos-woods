import Three.Decoupled.Queries
import Three.Window.Graph
import Three.Window.Inputs

/-!
# Numerical certificate for the decoupled comparison

The coarse and fine denominators are chosen separately. The estimates
use the actual ten-share node count and the retained Gaussian mass.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled

open w357961 w357961.w075803 w357961.w903466 w439130 w439130.E w439130.w873140
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

section ConcreteParameters

def z_dec : ℕ := 11497959 * 2 ^ 77
def Q_dec : ℕ := z_dec ^ 2
def k_sym_dec : ℕ := 3324
def k_sym_fine_dec : ℕ := 2229
def w_single_dec : ℕ := 82 * (Bridge.nodeCount + 3)
def sqrt_ws_dec : ℕ := 456792076546733750004919740184403
def r_t_dec : ℕ := 142945

def u0_dec : ℝ := 2813 / (10000 * (z_dec : ℝ) ^ 11)
def rad_dec : ℝ := 1890896529 / (2 : ℝ) ^ 2261
def eps_dec : ℝ := 3661301435785469788160 / (2 : ℝ) ^ 4532
def C_gap_dec : ℝ := 78728 / 1000
def t_min_dec : ℝ := (r_t_dec : ℝ) * (2 : ℝ) ^ 2218

theorem z_dec_pos : 0 < (z_dec : ℝ) := by
  exact_mod_cast (show 0 < z_dec by unfold z_dec; positivity)

theorem Q_dec_pos : 0 < (Q_dec : ℝ) := by
  exact_mod_cast (show 0 < Q_dec by unfold Q_dec z_dec; positivity)

theorem sqrt_Q_dec : Real.sqrt (Q_dec : ℝ) = (z_dec : ℝ) := by
  have h : (Q_dec : ℝ) = (z_dec : ℝ) ^ 2 := by unfold Q_dec; push_cast; ring
  rw [h, Real.sqrt_sq (Nat.cast_nonneg _)]

theorem u0_dec_pos : 0 < u0_dec := by
  unfold u0_dec; have := z_dec_pos; positivity

theorem rad_dec_pos : 0 < rad_dec := by unfold rad_dec; positivity

theorem eps_dec_pos : 0 < eps_dec := by unfold eps_dec; positivity

theorem Q_dec_bounds : 2 ^ 200 ≤ Q_dec ∧ Q_dec ≤ 2 ^ 202 := by
  constructor
  · unfold Q_dec z_dec; decide +kernel
  · unfold Q_dec z_dec; decide +kernel

theorem charge_dec : Q_dec ^ 12 ≤ Refine.smallCharge := by
  calc Q_dec ^ 12 ≤ (2 ^ 202) ^ 12 := Nat.pow_le_pow_left (Q_dec_bounds).2 12
    _ ≤ Refine.smallCharge := by unfold Refine.smallCharge; decide +kernel

theorem scale_le_Q_sq : (Bridge.scale : ℝ) ≤ (Q_dec : ℝ) ^ 2 := by
  exact_mod_cast (show Bridge.scale ≤ Q_dec ^ 2 by unfold Q_dec z_dec; decide +kernel)

theorem cap_le_Q_sq : Rule.capacity ≤ Q_dec ^ 2 := by
  have h1 : Rule.capacity ≤ 2 ^ 228 := le_of_lt Rule.capacity_small
  calc Rule.capacity ≤ 2 ^ 228 := h1
    _ ≤ (2 ^ 200) ^ 2 := by decide +kernel
    _ ≤ Q_dec ^ 2 := Nat.pow_le_pow_left (Q_dec_bounds).1 2

theorem w_single_q9 : w_single_dec * 4 ≤ Q_dec ^ 9 := by
  have hw : w_single_dec ≤ Rule.capacity := by
    unfold w_single_dec Rule.capacity; omega
  have h1 : Rule.capacity ≤ 2 ^ 228 := le_of_lt Rule.capacity_small
  calc w_single_dec * 4 ≤ 2 ^ 228 * 4 := Nat.mul_le_mul_right 4 (hw.trans h1)
    _ ≤ (2 ^ 200) ^ 9 := by decide +kernel
    _ ≤ Q_dec ^ 9 := Nat.pow_le_pow_left (Q_dec_bounds).1 9

theorem w_single_sqrt : w_single_dec ≤ sqrt_ws_dec ^ 2 := by
  unfold w_single_dec sqrt_ws_dec; decide +kernel

theorem slack_dec : 2 * Window.Broad.m ≤ Q_dec ^ 60 := by
  have hm : Window.Broad.m ≤ 2 ^ 1920 := le_of_lt Window.Broad.m_upper
  calc 2 * Window.Broad.m ≤ 2 * 2 ^ 1920 := Nat.mul_le_mul_left 2 hm
    _ ≤ (2 ^ 200) ^ 60 := by decide +kernel
    _ ≤ Q_dec ^ 60 := Nat.pow_le_pow_left (Q_dec_bounds).1 60

theorem k_sym_hk1 :
    3 * ((Q_dec : ℝ) ^ 16 * Real.sqrt Q_dec) ≤ (2 : ℝ) ^ k_sym_dec := by
  rw [sqrt_Q_dec]
  have hQ : (Q_dec : ℝ) ^ 16 * (z_dec : ℝ) = (z_dec : ℝ) ^ 33 := by
    unfold Q_dec; push_cast; ring
  rw [hQ]
  exact_mod_cast (show 3 * z_dec ^ 33 ≤ 2 ^ k_sym_dec by
    unfold z_dec k_sym_dec; decide +kernel)

theorem k_sym_hk2 : 2 ^ (2 * k_sym_dec) * 2 ≤ Q_dec ^ 50 := by
  calc 2 ^ (2 * k_sym_dec) * 2 ≤ (2 ^ 200) ^ 50 := by unfold k_sym_dec; decide +kernel
    _ ≤ Q_dec ^ 50 := Nat.pow_le_pow_left (Q_dec_bounds).1 50

theorem k_sym_hk3 : 2 * k_sym_dec ≤ 10 * Q_dec := by
  calc 2 * k_sym_dec ≤ 10 * 2 ^ 200 := by unfold k_sym_dec; decide +kernel
    _ ≤ 10 * Q_dec := Nat.mul_le_mul_left 10 (Q_dec_bounds).1

theorem k_sym_fine_hk2 : 2 ^ (2 * k_sym_fine_dec) * 2 ≤ Q_dec ^ 50 := by
  calc 2 ^ (2 * k_sym_fine_dec) * 2 ≤ (2 ^ 200) ^ 50 := by unfold k_sym_fine_dec; decide +kernel
    _ ≤ Q_dec ^ 50 := Nat.pow_le_pow_left (Q_dec_bounds).1 50

theorem k_sym_fine_hk3 : 2 * k_sym_fine_dec ≤ 10 * Q_dec := by
  calc 2 * k_sym_fine_dec ≤ 10 * 2 ^ 200 := by unfold k_sym_fine_dec; decide +kernel
    _ ≤ 10 * Q_dec := Nat.mul_le_mul_left 10 (Q_dec_bounds).1

theorem hexp_gap_dec : Real.exp (-(C_gap_dec ^ 2 / 2)) ≤ eps_dec / 580 := by
  have he1 : (27182818 / 10000000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h3099 : (27182818 / 10000000 : ℝ) ^ 3099 ≤ Real.exp (C_gap_dec ^ 2 / 2) := by
    calc (27182818 / 10000000 : ℝ) ^ 3099
        ≤ (Real.exp 1) ^ 3099 := pow_le_pow_left₀ (by norm_num) he1 3099
      _ = Real.exp ((3099 : ℕ) * 1) := (Real.exp_nat_mul 1 3099).symm
      _ ≤ Real.exp (C_gap_dec ^ 2 / 2) := by
          refine Real.exp_le_exp.2 ?_
          unfold C_gap_dec; norm_num
  have hcert : 580 / eps_dec ≤ (27182818 / 10000000 : ℝ) ^ 3099 := by
    unfold eps_dec
    rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 580 * 2 ^ 4532 * 10000000 ^ 3099 ≤
      27182818 ^ 3099 * 3661301435785469788160 by decide +kernel)
  have hle : 580 / eps_dec ≤ Real.exp (C_gap_dec ^ 2 / 2) := hcert.trans h3099
  have h1 : 580 ≤ Real.exp (C_gap_dec ^ 2 / 2) * eps_dec := (div_le_iff₀ eps_dec_pos).1 hle
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_mul_eq_mul_div, one_le_div (by norm_num : (0 : ℝ) < 580)]
  linarith

theorem hrow_rad_dec :
    eps_dec + 1 / (Q_dec : ℝ) ^ 60 ≤ rad_dec ^ 2 := by
  have hq60 : 1 / (Q_dec : ℝ) ^ 60 ≤ 1 / (2 : ℝ) ^ 4532 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hQ : (2 : ℝ) ^ 200 ≤ Q_dec := by exact_mod_cast (Q_dec_bounds).1
    calc (2 : ℝ) ^ 4532 ≤ ((2 : ℝ) ^ 200) ^ 60 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (Q_dec : ℝ) ^ 60 := pow_le_pow_left₀ (by norm_num) hQ 60
  calc eps_dec + 1 / (Q_dec : ℝ) ^ 60
      ≤ eps_dec + 1 / (2 : ℝ) ^ 4532 := by linarith only [hq60]
    _ ≤ rad_dec ^ 2 := by
        unfold eps_dec rad_dec
        rw [show (3661301435785469788160 : ℝ) / (2 : ℝ) ^ 4532 + 1 / (2 : ℝ) ^ 4532 =
            (3661301435785469788161 : ℝ) / (2 : ℝ) ^ 4532 by ring]
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : 3661301435785469788161 ≤ 1890896529 ^ 2 * 2 ^ 10 := by decide +kernel
        have hc' : (3661301435785469788161 : ℝ) ≤ (1890896529 : ℝ) ^ 2 * (2 : ℝ) ^ 10 := by
          exact_mod_cast hc
        calc (3661301435785469788161 : ℝ) * ((2 : ℝ) ^ 2261) ^ 2
            ≤ ((1890896529 : ℝ) ^ 2 * (2 : ℝ) ^ 10) * ((2 : ℝ) ^ 2261) ^ 2 :=
              mul_le_mul_of_nonneg_right hc' (by positivity)
          _ = 1890896529 ^ 2 * (2 : ℝ) ^ 4532 := by ring

theorem hup_k_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) (hQ : K.Q = Q_dec) :
    1761 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 / (2 : ℝ) ^ k_sym_fine_dec ≤
      1 / 2000 * u0_dec * K.w338779 := by
  have hLσ := h.L_le_sigma
  rw [hQ, sqrt_Q_dec, show (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 by
    unfold Q_dec; push_cast; ring]
  have hc : 1761 / 1000 * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) / (2 : ℝ) ^ k_sym_fine_dec ≤
      1 / 2000 * u0_dec := by
    unfold u0_dec k_sym_fine_dec
    have hz := z_dec_pos
    rw [show 1761 / 1000 * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) / (2 : ℝ) ^ 2229 =
        (1761 * 1633219 * (z_dec : ℝ) ^ 11) / (1000 * 1000000 * (2 : ℝ) ^ 2229) by ring]
    rw [show (1 / 2000 : ℝ) * (2813 / (10000 * (z_dec : ℝ) ^ 11)) =
        2813 / (2000 * 10000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 1761 * 1633219 * 2000 * 10000 * z_dec ^ 22 ≤
        2813 * 1000 * 1000000 * 2 ^ 2229 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 1761 * 1633219 * 2000 * 10000 * 11497959 ^ 22 ≤
          2813 * 1000 * 1000000 * 2 ^ 535 := by decide +kernel
      calc 1761 * 1633219 * 2000 * 10000 * (11497959 ^ 22 * 2 ^ (77 * 22))
          = (1761 * 1633219 * 2000 * 10000 * 11497959 ^ 22) * 2 ^ 1694 := by ring
        _ ≤ (2813 * 1000 * 1000000 * 2 ^ 535) * 2 ^ 1694 := Nat.mul_le_mul_right _ hs
        _ = 2813 * 1000 * 1000000 * 2 ^ 2229 := by rw [mul_assoc, ← pow_add]
    have hn' : (1761 : ℝ) * 1633219 * 2000 * 10000 * (z_dec : ℝ) ^ 22 ≤
        2813 * 1000 * 1000000 * (2 : ℝ) ^ 2229 := by exact_mod_cast hn
    linarith [show (1761 * 1633219 * (z_dec : ℝ) ^ 11) * (2000 * 10000 * (z_dec : ℝ) ^ 11) =
        1761 * 1633219 * 2000 * 10000 * (z_dec : ℝ) ^ 22 by ring]
  calc 1761 / 1000 * (z_dec : ℝ) ^ 11 * K.w014017 / (2 : ℝ) ^ k_sym_fine_dec
      ≤ 1761 / 1000 * (z_dec : ℝ) ^ 11 * (1633219 / 1000000 * K.w338779) /
          (2 : ℝ) ^ k_sym_fine_dec := by
        have := z_dec_pos; gcongr
    _ = (1761 / 1000 * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) / (2 : ℝ) ^ k_sym_fine_dec) *
          K.w338779 := by ring
    _ ≤ (1 / 2000 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 1 / 2000 * u0_dec * K.w338779 := by ring

theorem hup_rad_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) (hQ : K.Q = Q_dec) :
    normRateFine K.Q k_sym_fine_dec * K.w014017 * rad_dec ≤
      154 / 1000 * u0_dec * K.w338779 := by
  have hLσ := h.L_le_sigma
  rw [hQ]
  have hnr : normRateFine Q_dec k_sym_fine_dec =
      141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 := by
    unfold normRateFine
    rw [sqrt_Q_dec, show (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 by
      unfold Q_dec; push_cast; ring]
  rw [hnr]
  have hc : 141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 *
      (1633219 / 1000000) * rad_dec ≤ 154 / 1000 * u0_dec := by
    unfold rad_dec u0_dec k_sym_fine_dec
    have hz := z_dec_pos
    rw [show (141 / 10 : ℝ) * ((2229 : ℕ) : ℝ) * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) *
        (1890896529 / (2 : ℝ) ^ 2261) =
        (141 * 2229 * 1633219 * 1890896529 * (z_dec : ℝ) ^ 11) /
          (10 * 1000000 * (2 : ℝ) ^ 2261) by push_cast; ring]
    rw [show (154 / 1000 : ℝ) * (2813 / (10000 * (z_dec : ℝ) ^ 11)) =
        (154 * 2813) / (1000 * 10000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 141 * 2229 * 1633219 * 1890896529 * 1000 * 10000 * z_dec ^ 22 ≤
        154 * 2813 * 10 * 1000000 * 2 ^ 2261 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 141 * 2229 * 1633219 * 1890896529 * 1000 * 10000 * 11497959 ^ 22 ≤
          154 * 2813 * 10 * 1000000 * 2 ^ 567 := by decide +kernel
      calc 141 * 2229 * 1633219 * 1890896529 * 1000 * 10000 * (11497959 ^ 22 * 2 ^ (77 * 22))
          = (141 * 2229 * 1633219 * 1890896529 * 1000 * 10000 * 11497959 ^ 22) * 2 ^ 1694 := by ring
        _ ≤ (154 * 2813 * 10 * 1000000 * 2 ^ 567) * 2 ^ 1694 := Nat.mul_le_mul_right _ hs
        _ = 154 * 2813 * 10 * 1000000 * 2 ^ 2261 := by rw [mul_assoc, ← pow_add]
    have hn' : (141 : ℝ) * 2229 * 1633219 * 1890896529 * 1000 * 10000 * (z_dec : ℝ) ^ 22 ≤
        154 * 2813 * 10 * 1000000 * (2 : ℝ) ^ 2261 := by exact_mod_cast hn
    linarith [show (141 * 2229 * 1633219 * 1890896529 * (z_dec : ℝ) ^ 11) *
        (1000 * 10000 * (z_dec : ℝ) ^ 11) =
        141 * 2229 * 1633219 * 1890896529 * 1000 * 10000 * (z_dec : ℝ) ^ 22 by ring]
  calc 141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 * K.w014017 * rad_dec
      ≤ 141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000 * K.w338779) * rad_dec := by
        have := z_dec_pos; have := rad_dec_pos; unfold k_sym_fine_dec; gcongr
    _ = (141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000) * rad_dec) * K.w338779 := by ring
    _ ≤ (154 / 1000 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 154 / 1000 * u0_dec * K.w338779 := by ring

theorem hmat_rad_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) (hQ : K.Q = Q_dec) :
    normRateDec K.Q k_sym_dec * K.w014017 * rad_dec ≤
      3 / 2 * u0_dec * K.w338779 := by
  have hLσ := h.L_le_sigma
  rw [hQ]
  have hnr : normRateDec Q_dec k_sym_dec = 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 := by
    unfold normRateDec
    rw [sqrt_Q_dec, show (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 by
      unfold Q_dec; push_cast; ring]
  rw [hnr]
  have hc : 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) * rad_dec ≤
      3 / 2 * u0_dec := by
    unfold rad_dec u0_dec k_sym_dec
    have hz := z_dec_pos
    rw [show (21 : ℝ) * ((3324 : ℕ) : ℝ) * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) *
        (1890896529 / (2 : ℝ) ^ 2261) =
        (21 * 3324 * 1633219 * 1890896529 * (z_dec : ℝ) ^ 11) /
          (1000000 * (2 : ℝ) ^ 2261) by push_cast; ring]
    rw [show (3 / 2 : ℝ) * (2813 / (10000 * (z_dec : ℝ) ^ 11)) =
        (3 * 2813) / (2 * 10000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 21 * 3324 * 1633219 * 1890896529 * 2 * 10000 * z_dec ^ 22 ≤
        3 * 2813 * 1000000 * 2 ^ 2261 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 21 * 3324 * 1633219 * 1890896529 * 2 * 10000 * 11497959 ^ 22 ≤
          3 * 2813 * 1000000 * 2 ^ 567 := by decide +kernel
      calc 21 * 3324 * 1633219 * 1890896529 * 2 * 10000 * (11497959 ^ 22 * 2 ^ (77 * 22))
          = (21 * 3324 * 1633219 * 1890896529 * 2 * 10000 * 11497959 ^ 22) * 2 ^ 1694 := by ring
        _ ≤ (3 * 2813 * 1000000 * 2 ^ 567) * 2 ^ 1694 := Nat.mul_le_mul_right _ hs
        _ = 3 * 2813 * 1000000 * 2 ^ 2261 := by rw [mul_assoc, ← pow_add]
    have hn' : (21 : ℝ) * 3324 * 1633219 * 1890896529 * 2 * 10000 * (z_dec : ℝ) ^ 22 ≤
        3 * 2813 * 1000000 * (2 : ℝ) ^ 2261 := by exact_mod_cast hn
    linarith [show (21 * 3324 * 1633219 * 1890896529 * (z_dec : ℝ) ^ 11) *
        (2 * 10000 * (z_dec : ℝ) ^ 11) =
        21 * 3324 * 1633219 * 1890896529 * 2 * 10000 * (z_dec : ℝ) ^ 22 by ring]
  calc 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * K.w014017 * rad_dec
      ≤ 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000 * K.w338779) * rad_dec := by
        have := z_dec_pos; have := rad_dec_pos; unfold k_sym_dec; gcongr
    _ = (21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000) * rad_dec) * K.w338779 := by ring
    _ ≤ (3 / 2 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 3 / 2 * u0_dec * K.w338779 := by ring

theorem hlow_step_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) (hQ : K.Q = Q_dec) :
    3 * (1761 / 1000) * Real.sqrt eps_dec * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 ≤
      1 / 2000 * u0_dec * K.w338779 := by
  have hLσ := h.L_le_sigma
  rw [hQ, sqrt_Q_dec, show (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 by
    unfold Q_dec; push_cast; ring]
  have hc : 863 / 100 * Real.sqrt eps_dec * (z_dec : ℝ) ^ 11 ≤ 1 / 2000 * u0_dec := by
    have hz := z_dec_pos
    refine (sq_le_sq₀ (by positivity) (by have := u0_dec_pos; positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt eps_dec_pos.le]
    unfold eps_dec u0_dec
    rw [show (1 / 2000 * (2813 / (10000 * (z_dec : ℝ) ^ 11))) ^ 2 =
      (2813 : ℝ) ^ 2 / (20000000 ^ 2 * (z_dec : ℝ) ^ 22) by ring]
    rw [show (863 / 100 : ℝ) ^ 2 * (3661301435785469788160 / (2 : ℝ) ^ 4532) *
        ((z_dec : ℝ) ^ 11) ^ 2 =
      (863 ^ 2 * 3661301435785469788160 * (z_dec : ℝ) ^ 22) / (100 ^ 2 * (2 : ℝ) ^ 4532) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 863 ^ 2 * 3661301435785469788160 * z_dec ^ 44 * 20000000 ^ 2 ≤
        100 ^ 2 * 2813 ^ 2 * 2 ^ 4532 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hsmall : 863 ^ 2 * 3661301435785469788160 * 11497959 ^ 44 * 20000000 ^ 2 ≤
          100 ^ 2 * 2813 ^ 2 * 2 ^ 1144 := by decide +kernel
      calc 863 ^ 2 * 3661301435785469788160 * (11497959 ^ 44 * 2 ^ (77 * 44)) * 20000000 ^ 2
          = (863 ^ 2 * 3661301435785469788160 * 11497959 ^ 44 * 20000000 ^ 2) * 2 ^ 3388 := by ring
        _ ≤ (100 ^ 2 * 2813 ^ 2 * 2 ^ 1144) * 2 ^ 3388 := Nat.mul_le_mul_right _ hsmall
        _ = 100 ^ 2 * 2813 ^ 2 * 2 ^ 4532 := by rw [mul_assoc, ← pow_add]
    have hreal : (863 : ℝ) ^ 2 * 3661301435785469788160 * (z_dec : ℝ) ^ 44 * 20000000 ^ 2 ≤
        100 ^ 2 * 2813 ^ 2 * (2 : ℝ) ^ 4532 := by exact_mod_cast hnat
    linarith [show (863 ^ 2 * 3661301435785469788160 * (z_dec : ℝ) ^ 22) *
        (20000000 ^ 2 * (z_dec : ℝ) ^ 22) =
        863 ^ 2 * 3661301435785469788160 * (z_dec : ℝ) ^ 44 * 20000000 ^ 2 by ring]
  have h863 : (3 * (1761 / 1000) * (1633219 / 1000000) : ℝ) ≤ 863 / 100 := by norm_num
  calc 3 * (1761 / 1000) * Real.sqrt eps_dec * (z_dec : ℝ) ^ 11 * K.w014017
      ≤ 3 * (1761 / 1000) * Real.sqrt eps_dec * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000 * K.w338779) := by
        have := z_dec_pos; gcongr
    _ = ((3 * (1761 / 1000) * (1633219 / 1000000)) *
          (Real.sqrt eps_dec * (z_dec : ℝ) ^ 11)) * K.w338779 := by ring
    _ ≤ ((863 / 100) * (Real.sqrt eps_dec * (z_dec : ℝ) ^ 11)) * K.w338779 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h863 (by have := z_dec_pos; positivity)) h.w604020.le
    _ = (863 / 100 * Real.sqrt eps_dec * (z_dec : ℝ) ^ 11) * K.w338779 := by ring
    _ ≤ (1 / 2000 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 1 / 2000 * u0_dec * K.w338779 := by ring

theorem t_prec_dec {t : ℝ} (ht : t_min_dec ≤ t) :
    258474853 * (Q_dec : ℝ) ^ 33 ≤ t ^ 3 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 3)
  have hnat : 258474853 * Q_dec ^ 33 ≤ (r_t_dec * 2 ^ 2218) ^ 3 := by
    have hQ : Q_dec ≤ 2 ^ 202 := (Q_dec_bounds).2
    calc 258474853 * Q_dec ^ 33 ≤ 258474853 * (2 ^ 202) ^ 33 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 33)
      _ ≤ (r_t_dec * 2 ^ 2218) ^ 3 := by unfold r_t_dec; decide +kernel
  have hreal : (258474853 : ℝ) * (Q_dec : ℝ) ^ 33 ≤ ((r_t_dec : ℝ) * (2 : ℝ) ^ 2218) ^ 3 := by
    exact_mod_cast hnat
  simpa only [t_min_dec] using hreal

theorem t_H_dec {t : ℝ} (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    3201 / t ≤ 1 / (2 * (Q_dec : ℝ) ^ 11) := by
  have hQ := Q_dec_pos
  rw [div_le_div_iff₀ ht0 (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht zero_le_one)
  rw [one_mul]
  have hnat : 3201 * (2 * Q_dec ^ 11) ≤ r_t_dec * 2 ^ 2218 := by
    have hQ202 : Q_dec ≤ 2 ^ 202 := (Q_dec_bounds).2
    calc 3201 * (2 * Q_dec ^ 11) ≤ 3201 * (2 * (2 ^ 202) ^ 11) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ202 11))
      _ ≤ r_t_dec * 2 ^ 2218 := by unfold r_t_dec; decide +kernel
  have hreal : (3201 : ℝ) * (2 * (Q_dec : ℝ) ^ 11) ≤ (r_t_dec : ℝ) * (2 : ℝ) ^ 2218 := by
    exact_mod_cast hnat
  simpa only [t_min_dec] using hreal

theorem t_small_gap_dec {A : v746865} {d : v622112 A} {S : w361980 d 2}
    {t : ℝ} (h199 : S.w199728 ≤ 2 * (S.lam : ℝ) / t ^ 2) (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    C_gap_dec * (4 * S.w199728) ≤ 667 / 1000 * (S.lam : ℝ) * eps_dec := by
  have ht2 : (8 * 78728 * 1000 : ℝ) / (1000 * 667 * eps_dec) ≤ t ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 2)
    unfold eps_dec
    rw [show (1000 : ℝ) * 667 * (3661301435785469788160 / (2 : ℝ) ^ 4532) =
      (1000 * 667 * 3661301435785469788160) / (2 : ℝ) ^ 4532 by ring]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hnat : 8 * 78728 * 1000 * 2 ^ 4532 ≤
        (r_t_dec * 2 ^ 2218) ^ 2 * (1000 * 667 * 3661301435785469788160) := by
      unfold r_t_dec
      rw [mul_pow, ← pow_mul]
      have hs : 8 * 78728 * 1000 * 2 ^ 96 ≤
          142945 ^ 2 * (1000 * 667 * 3661301435785469788160) := by decide +kernel
      calc 8 * 78728 * 1000 * 2 ^ 4532 = (8 * 78728 * 1000 * 2 ^ 96) * 2 ^ 4436 := by ring
        _ ≤ (142945 ^ 2 * (1000 * 667 * 3661301435785469788160)) * 2 ^ 4436 :=
            Nat.mul_le_mul_right _ hs
        _ = 142945 ^ 2 * 2 ^ (2218 * 2) * (1000 * 667 * 3661301435785469788160) := by ring
    have hreal : (8 * 78728 * 1000 : ℝ) * (2 : ℝ) ^ 4532 ≤
        ((r_t_dec : ℝ) * (2 : ℝ) ^ 2218) ^ 2 * (1000 * 667 * 3661301435785469788160) := by
      exact_mod_cast hnat
    simpa only [t_min_dec] using hreal
  have hfrac : 8 * C_gap_dec / t ^ 2 ≤ 667 / 1000 * eps_dec := by
    rw [div_le_iff₀ (pow_pos ht0 2)]
    rw [div_le_iff₀ (mul_pos (by norm_num) eps_dec_pos)] at ht2
    unfold C_gap_dec
    linarith
  calc C_gap_dec * (4 * S.w199728)
      ≤ C_gap_dec * (4 * (2 * (S.lam : ℝ) / t ^ 2)) := by
        unfold C_gap_dec; gcongr
    _ = (8 * C_gap_dec / t ^ 2) * (S.lam : ℝ) := by ring
    _ ≤ (667 / 1000 * eps_dec) * (S.lam : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac S.lam.coe_nonneg
    _ = 667 / 1000 * (S.lam : ℝ) * eps_dec := by ring

theorem t_err_gap_dec {L t : ℝ} (hL : 0 < L) (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    2 * ((L * (130 / t ^ 3)) / (327 / 10000 * L * eps_dec)) ^ 2 ≤ eps_dec / 25 := by
  have heq : (L * (130 / t ^ 3)) / (327 / 10000 * L * eps_dec) =
      1300000 / (327 * t ^ 3 * eps_dec) := by
    have := hL.ne'; have := ht0.ne'; have := eps_dec_pos.ne'
    field_simp; ring
  rw [heq, div_pow, mul_div_assoc',
    div_le_div_iff₀ (by have := eps_dec_pos; positivity) (by norm_num)]
  have ht6 : (2 * 1300000 ^ 2 * 25 : ℝ) ≤ (327 * t ^ 3 * eps_dec) ^ 2 * eps_dec := by
    have ht_pow : t_min_dec ^ 6 ≤ t ^ 6 :=
      pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 6
    calc (2 * 1300000 ^ 2 * 25 : ℝ)
        ≤ 327 ^ 2 * t_min_dec ^ 6 * eps_dec ^ 3 := by
          unfold eps_dec
          rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
          have hnat : 2 * 1300000 ^ 2 * 25 * (2 ^ 4532) ^ 3 ≤
              327 ^ 2 * (r_t_dec * 2 ^ 2218) ^ 6 * 3661301435785469788160 ^ 3 := by
            unfold r_t_dec
            rw [mul_pow, ← pow_mul, ← pow_mul]
            have hs : 2 * 1300000 ^ 2 * 25 * 2 ^ 288 ≤
                327 ^ 2 * 142945 ^ 6 * 3661301435785469788160 ^ 3 := by decide +kernel
            calc 2 * 1300000 ^ 2 * 25 * 2 ^ (4532 * 3)
                = (2 * 1300000 ^ 2 * 25 * 2 ^ 288) * 2 ^ 13308 := by ring
              _ ≤ (327 ^ 2 * 142945 ^ 6 * 3661301435785469788160 ^ 3) * 2 ^ 13308 :=
                  Nat.mul_le_mul_right _ hs
              _ = 327 ^ 2 * (142945 ^ 6 * 2 ^ (2218 * 6)) * 3661301435785469788160 ^ 3 := by ring
          have hreal : (2 * 1300000 ^ 2 * 25 : ℝ) * ((2 : ℝ) ^ 4532) ^ 3 ≤
              327 ^ 2 * ((r_t_dec : ℝ) * (2 : ℝ) ^ 2218) ^ 6 * 3661301435785469788160 ^ 3 := by
            exact_mod_cast hnat
          simpa only [t_min_dec] using hreal
      _ ≤ 327 ^ 2 * t ^ 6 * eps_dec ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_pow (by norm_num))
            (pow_nonneg eps_dec_pos.le 3)
      _ = (327 * t ^ 3 * eps_dec) ^ 2 * eps_dec := by ring
  linarith

def c_eta_num : ℕ :=
  460582885587358320057002533727913340025249089774686488323602155862395443848

def eta_dec : ℝ := ((c_eta_num : ℝ) / 1000000000) * u0_dec

theorem graph_P_count : w756867 Window.graph.f.P = Bridge.nodeCount := by
  change w756867 (Window.combined.map (w300223 Window.e)) = Bridge.nodeCount
  rw [w935253, Window.combined_count]

theorem graph_fg_le : Window.graph.f.g ≤ 3338690 / 1000000000 := by
  change (1 - Window.e) * Window.price ≤ 3338690 / 1000000000
  norm_num [Window.e, Window.price]

theorem graph_diff_le {y : Window.table.V → Window.table.ι → ℤ} {J : ℝ}
    (hgoal : v023688 (y .goal .W) / J = 999994 / 1000000) :
    |Arithmetic.costs Window.adjusted y J Window.graph.r.z Window.graph.f.ϖ *
      Window.graph.f.g - Window.graph.r.γ| ≤ 1082 / 1000000000 := by
  change |v023688 (y .goal .W) / J * ((1 - Window.e) * Window.price) -
    ((1 - Window.e) * Window.gamma + Window.e)| ≤ 1082 / 1000000000
  rw [hgoal]
  norm_num [Window.e, Window.price, Window.gamma]

theorem split_pay_dec :
    (((84 * w756867 Window.graph.f.P + 1000 : ℕ) : ℝ) * (155 / 1000 * u0_dec) +
        ((33 * w756867 Window.graph.f.P + 600 : ℕ) : ℝ) *
          (232 / 1000 * u0_dec + 1 / 1000 * u0_dec) +
        8050 * u0_dec + (liouWidth sqrt_ws_dec : ℝ) * u0_dec) / Window.Broad.s.base.N +
      (1082 / 1000000000 : ℝ) * (((33 * w756867 Window.graph.f.P + 377 : ℕ) : ℝ) * (327 * u0_dec)) +
      (3338690 / 1000000000 : ℝ) * (((33 * w756867 Window.graph.f.P + 459 : ℕ) : ℝ) * (327 * u0_dec)) ≤
    eta_dec := by
  rw [graph_P_count, Window.Broad.width]
  unfold eta_dec
  have heq : ((((84 * Bridge.nodeCount + 1000 : ℕ) : ℝ) * (155 / 1000) +
        ((33 * Bridge.nodeCount + 600 : ℕ) : ℝ) * (233 / 1000) +
        8050 + (liouWidth sqrt_ws_dec : ℝ)) / (1 / 7) +
      (1082 / 1000000000 : ℝ) * (((33 * Bridge.nodeCount + 377 : ℕ) : ℝ) * 327) +
      (3338690 / 1000000000 : ℝ) * (((33 * Bridge.nodeCount + 459 : ℕ) : ℝ) * 327)) ≤
      (c_eta_num : ℝ) / 1000000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]
    have hnat : 7 * ((84 * Bridge.nodeCount + 1000) * 155 +
          (33 * Bridge.nodeCount + 600) * 233 +
          (8050 + liouWidth sqrt_ws_dec) * 1000) * 1000000 +
        (33 * Bridge.nodeCount + 377) * 327 * 1082 +
        (33 * Bridge.nodeCount + 459) * 327 * 3338690 ≤ c_eta_num := by
      unfold liouWidth matWidth sqrt_ws_dec c_eta_num; decide +kernel
    have hreal : (7 : ℝ) * (((84 * Bridge.nodeCount + 1000 : ℕ) : ℝ) * 155 +
          ((33 * Bridge.nodeCount + 600 : ℕ) : ℝ) * 233 +
          (8050 + (liouWidth sqrt_ws_dec : ℝ)) * 1000) * 1000000 +
        ((33 * Bridge.nodeCount + 377 : ℕ) : ℝ) * 327 * 1082 +
        ((33 * Bridge.nodeCount + 459 : ℕ) : ℝ) * 327 * 3338690 ≤ c_eta_num := by
      exact_mod_cast hnat
    linarith
  have hmul := mul_le_mul_of_nonneg_right heq u0_dec_pos.le
  linarith

theorem window_pay_dec :
    Window.Broad.F * eta_dec ≤ (1 - Window.e) * (218759 / 1000000 * Window.e) := by
  unfold Window.Broad.F eta_dec u0_dec Window.e
  have hz := z_dec_pos
  rw [show ((Volume.factor 59 Window.Broad.D : ℕ) : ℝ) *
      (((c_eta_num : ℝ) / 1000000000) * (2813 / (10000 * (z_dec : ℝ) ^ 11))) =
      (((Volume.factor 59 Window.Broad.D : ℕ) : ℝ) * c_eta_num * 2813) /
        (10000000000000 * (z_dec : ℝ) ^ 11) by ring]
  rw [show (1 - (1 / 203286 : ℝ)) * (218759 / 1000000 * (1 / 203286 : ℝ)) =
      (203285 * 218759 : ℝ) / (1000000 * 203286 ^ 2) by norm_num]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show Volume.factor 59 Window.Broad.D * c_eta_num * 2813 *
      (1000000 * 203286 ^ 2) ≤ 203285 * 218759 * (10000000000000 * z_dec ^ 11) by
    unfold Volume.factor Window.Broad.D c_eta_num z_dec; decide +kernel)

#print axioms t_small_gap_dec
#print axioms split_pay_dec
#print axioms window_pay_dec

end ConcreteParameters
end ErdosWoods.Three.Decoupled
