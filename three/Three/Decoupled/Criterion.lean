import Three.Decoupled.Queries
import Three.Window.Criterion
import Three.Cutoff.Solution

/-!
# Height criterion `H = 279926` from the decoupled frame and balanced split-error lattice

Instantiates `ParamsDec`, `PrimeLiftDec`, `QueryParams`, `splitLattice_of_queries`, and
`Charts.Test.transferSplit` on `Window.graph` at the decoupled ramp scale
`Q_dec = (29184045 * 2^77)^2 ≈ 2^{203.62}` and fine Gaussian-coupling scale
`ε_step = 4201449022516347902 / 2^4578 ≈ 2^{-4516.12}`, proving `Threshold.Estimate ((2 : ℝ) ^ 279926)`.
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

def z_dec : ℕ := 29184045 * 2 ^ 77
def Q_dec : ℕ := z_dec ^ 2
def k_sym_dec : ℕ := 3380
def k_sym_fine_dec : ℕ := 2254
def w_single_dec : ℕ := 82 * (Bridge.nodeCount + 3)
def sqrt_ws_dec : ℕ := 41530358471531351284692209279240968
def r_t_dec : ℕ := 8204901

def u0_dec : ℝ := 2813 / (10000 * (z_dec : ℝ) ^ 11)
def rad_dec : ℝ := 64054489 / (2 : ℝ) ^ 2284
def eps_dec : ℝ := 4201449022516347902 / (2 : ℝ) ^ 4578
def C_gap_dec : ℝ := 79209 / 1000
def t_min_dec : ℝ := (r_t_dec : ℝ) * (2 : ℝ) ^ 2241

private theorem z_dec_pos : 0 < (z_dec : ℝ) := by
  exact_mod_cast (show 0 < z_dec by unfold z_dec; positivity)

private theorem Q_dec_pos : 0 < (Q_dec : ℝ) := by
  exact_mod_cast (show 0 < Q_dec by unfold Q_dec z_dec; positivity)

private theorem sqrt_Q_dec : Real.sqrt (Q_dec : ℝ) = (z_dec : ℝ) := by
  have h : (Q_dec : ℝ) = (z_dec : ℝ) ^ 2 := by unfold Q_dec; push_cast; ring
  rw [h, Real.sqrt_sq (Nat.cast_nonneg _)]

private theorem u0_dec_pos : 0 < u0_dec := by
  unfold u0_dec; have := z_dec_pos; positivity

private theorem rad_dec_pos : 0 < rad_dec := by unfold rad_dec; positivity

private theorem eps_dec_pos : 0 < eps_dec := by unfold eps_dec; positivity

private theorem Q_dec_bounds : 2 ^ 203 ≤ Q_dec ∧ Q_dec ≤ 2 ^ 204 := by
  constructor
  · unfold Q_dec z_dec; decide +kernel
  · unfold Q_dec z_dec; decide +kernel

private theorem charge_dec : Q_dec ^ 12 ≤ Refine.smallCharge := by
  calc Q_dec ^ 12 ≤ (2 ^ 204) ^ 12 := Nat.pow_le_pow_left (Q_dec_bounds).2 12
    _ ≤ Refine.smallCharge := by unfold Refine.smallCharge; decide +kernel

private theorem scale_le_Q_sq : (Bridge.scale : ℝ) ≤ (Q_dec : ℝ) ^ 2 := by
  exact_mod_cast (show Bridge.scale ≤ Q_dec ^ 2 by unfold Q_dec z_dec; decide +kernel)

private theorem cap_le_Q_sq : Rule.capacity ≤ Q_dec ^ 2 := by
  have h1 : Rule.capacity ≤ 2 ^ 231 := le_of_lt Rule.capacity_small
  calc Rule.capacity ≤ 2 ^ 231 := h1
    _ ≤ (2 ^ 203) ^ 2 := by decide +kernel
    _ ≤ Q_dec ^ 2 := Nat.pow_le_pow_left (Q_dec_bounds).1 2

private theorem w_single_q9 : w_single_dec * 4 ≤ Q_dec ^ 9 := by
  have hw : w_single_dec ≤ Rule.capacity := by
    unfold w_single_dec Rule.capacity; omega
  have h1 : Rule.capacity ≤ 2 ^ 231 := le_of_lt Rule.capacity_small
  calc w_single_dec * 4 ≤ 2 ^ 231 * 4 := Nat.mul_le_mul_right 4 (hw.trans h1)
    _ ≤ (2 ^ 203) ^ 9 := by decide +kernel
    _ ≤ Q_dec ^ 9 := Nat.pow_le_pow_left (Q_dec_bounds).1 9

private theorem w_single_sqrt : w_single_dec ≤ sqrt_ws_dec ^ 2 := by
  unfold w_single_dec sqrt_ws_dec; decide +kernel

private theorem slack_dec : 2 * Window.Broad.m ≤ Q_dec ^ 60 := by
  have hm : Window.Broad.m ≤ 2 ^ 1920 := le_of_lt Window.Broad.m_upper
  calc 2 * Window.Broad.m ≤ 2 * 2 ^ 1920 := Nat.mul_le_mul_left 2 hm
    _ ≤ (2 ^ 203) ^ 60 := by decide +kernel
    _ ≤ Q_dec ^ 60 := Nat.pow_le_pow_left (Q_dec_bounds).1 60

private theorem k_sym_hk1 :
    3 * ((Q_dec : ℝ) ^ 16 * Real.sqrt Q_dec) ≤ (2 : ℝ) ^ k_sym_dec := by
  rw [sqrt_Q_dec]
  have hQ : (Q_dec : ℝ) ^ 16 * (z_dec : ℝ) = (z_dec : ℝ) ^ 33 := by
    unfold Q_dec; push_cast; ring
  rw [hQ]
  exact_mod_cast (show 3 * z_dec ^ 33 ≤ 2 ^ k_sym_dec by
    unfold z_dec k_sym_dec; decide +kernel)

private theorem k_sym_hk2 : 2 ^ (2 * k_sym_dec) * 2 ≤ Q_dec ^ 50 := by
  calc 2 ^ (2 * k_sym_dec) * 2 ≤ (2 ^ 203) ^ 50 := by unfold k_sym_dec; decide +kernel
    _ ≤ Q_dec ^ 50 := Nat.pow_le_pow_left (Q_dec_bounds).1 50

private theorem k_sym_hk3 : 2 * k_sym_dec ≤ 10 * Q_dec := by
  calc 2 * k_sym_dec ≤ 10 * 2 ^ 203 := by unfold k_sym_dec; decide +kernel
    _ ≤ 10 * Q_dec := Nat.mul_le_mul_left 10 (Q_dec_bounds).1

private theorem k_sym_fine_hk2 : 2 ^ (2 * k_sym_fine_dec) * 2 ≤ Q_dec ^ 50 := by
  calc 2 ^ (2 * k_sym_fine_dec) * 2 ≤ (2 ^ 203) ^ 50 := by unfold k_sym_fine_dec; decide +kernel
    _ ≤ Q_dec ^ 50 := Nat.pow_le_pow_left (Q_dec_bounds).1 50

private theorem k_sym_fine_hk3 : 2 * k_sym_fine_dec ≤ 10 * Q_dec := by
  calc 2 * k_sym_fine_dec ≤ 10 * 2 ^ 203 := by unfold k_sym_fine_dec; decide +kernel
    _ ≤ 10 * Q_dec := Nat.mul_le_mul_left 10 (Q_dec_bounds).1

private theorem hexp_gap_dec : Real.exp (-(C_gap_dec ^ 2 / 2)) ≤ eps_dec / 580 := by
  have he1 : (27182818 / 10000000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h3137 : (27182818 / 10000000 : ℝ) ^ 3137 ≤ Real.exp (C_gap_dec ^ 2 / 2) := by
    calc (27182818 / 10000000 : ℝ) ^ 3137
        ≤ (Real.exp 1) ^ 3137 := pow_le_pow_left₀ (by norm_num) he1 3137
      _ = Real.exp ((3137 : ℕ) * 1) := (Real.exp_nat_mul 1 3137).symm
      _ ≤ Real.exp (C_gap_dec ^ 2 / 2) := by
          refine Real.exp_le_exp.2 ?_
          unfold C_gap_dec; norm_num
  have hcert : 580 / eps_dec ≤ (27182818 / 10000000 : ℝ) ^ 3137 := by
    unfold eps_dec
    rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 580 * 2 ^ 4578 * 10000000 ^ 3137 ≤
      27182818 ^ 3137 * 4201449022516347902 by decide +kernel)
  have hle : 580 / eps_dec ≤ Real.exp (C_gap_dec ^ 2 / 2) := hcert.trans h3137
  have h1 : 580 ≤ Real.exp (C_gap_dec ^ 2 / 2) * eps_dec := (div_le_iff₀ eps_dec_pos).1 hle
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_mul_eq_mul_div, one_le_div (by norm_num : (0 : ℝ) < 580)]
  linarith

private theorem hrow_rad_dec :
    eps_dec + 1 / (Q_dec : ℝ) ^ 60 ≤ rad_dec ^ 2 := by
  have hq60 : 1 / (Q_dec : ℝ) ^ 60 ≤ 1 / (2 : ℝ) ^ 4578 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hQ : (2 : ℝ) ^ 203 ≤ Q_dec := by exact_mod_cast (Q_dec_bounds).1
    calc (2 : ℝ) ^ 4578 ≤ ((2 : ℝ) ^ 203) ^ 60 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (Q_dec : ℝ) ^ 60 := pow_le_pow_left₀ (by norm_num) hQ 60
  calc eps_dec + 1 / (Q_dec : ℝ) ^ 60
      ≤ eps_dec + 1 / (2 : ℝ) ^ 4578 := by linarith only [hq60]
    _ ≤ rad_dec ^ 2 := by
        unfold eps_dec rad_dec
        rw [show (4201449022516347902 : ℝ) / (2 : ℝ) ^ 4578 + 1 / (2 : ℝ) ^ 4578 =
            (4201449022516347903 : ℝ) / (2 : ℝ) ^ 4578 by ring]
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : 4201449022516347903 ≤ 64054489 ^ 2 * 2 ^ 10 := by decide +kernel
        have hc' : (4201449022516347903 : ℝ) ≤ (64054489 : ℝ) ^ 2 * (2 : ℝ) ^ 10 := by
          exact_mod_cast hc
        calc (4201449022516347903 : ℝ) * ((2 : ℝ) ^ 2284) ^ 2
            ≤ ((64054489 : ℝ) ^ 2 * (2 : ℝ) ^ 10) * ((2 : ℝ) ^ 2284) ^ 2 :=
              mul_le_mul_of_nonneg_right hc' (by positivity)
          _ = 64054489 ^ 2 * (2 : ℝ) ^ 4578 := by ring

private theorem hup_k_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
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
    rw [show 1761 / 1000 * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) / (2 : ℝ) ^ 2254 =
        (1761 * 1633219 * (z_dec : ℝ) ^ 11) / (1000 * 1000000 * (2 : ℝ) ^ 2254) by ring]
    rw [show (1 / 2000 : ℝ) * (2813 / (10000 * (z_dec : ℝ) ^ 11)) =
        2813 / (2000 * 10000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 1761 * 1633219 * 2000 * 10000 * z_dec ^ 22 ≤
        2813 * 1000 * 1000000 * 2 ^ 2254 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 1761 * 1633219 * 2000 * 10000 * 29184045 ^ 22 ≤
          2813 * 1000 * 1000000 * 2 ^ 560 := by decide +kernel
      calc 1761 * 1633219 * 2000 * 10000 * (29184045 ^ 22 * 2 ^ (77 * 22))
          = (1761 * 1633219 * 2000 * 10000 * 29184045 ^ 22) * 2 ^ 1694 := by ring
        _ ≤ (2813 * 1000 * 1000000 * 2 ^ 560) * 2 ^ 1694 := Nat.mul_le_mul_right _ hs
        _ = 2813 * 1000 * 1000000 * 2 ^ 2254 := by rw [mul_assoc, ← pow_add]
    have hn' : (1761 : ℝ) * 1633219 * 2000 * 10000 * (z_dec : ℝ) ^ 22 ≤
        2813 * 1000 * 1000000 * (2 : ℝ) ^ 2254 := by exact_mod_cast hn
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

private theorem hup_rad_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) (hQ : K.Q = Q_dec) :
    normRateFine K.Q k_sym_fine_dec * K.w014017 * rad_dec ≤
      499 / 1000 * u0_dec * K.w338779 := by
  have hLσ := h.L_le_sigma
  rw [hQ]
  have hnr : normRateFine Q_dec k_sym_fine_dec =
      141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 := by
    unfold normRateFine
    rw [sqrt_Q_dec, show (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 by
      unfold Q_dec; push_cast; ring]
  rw [hnr]
  have hc : 141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 *
      (1633219 / 1000000) * rad_dec ≤ 499 / 1000 * u0_dec := by
    unfold rad_dec u0_dec k_sym_fine_dec
    have hz := z_dec_pos
    rw [show (141 / 10 : ℝ) * ((2254 : ℕ) : ℝ) * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) *
        (64054489 / (2 : ℝ) ^ 2284) =
        (141 * 2254 * 1633219 * 64054489 * (z_dec : ℝ) ^ 11) /
          (10 * 1000000 * (2 : ℝ) ^ 2284) by push_cast; ring]
    rw [show (499 / 1000 : ℝ) * (2813 / (10000 * (z_dec : ℝ) ^ 11)) =
        (499 * 2813) / (1000 * 10000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 141 * 2254 * 1633219 * 64054489 * 1000 * 10000 * z_dec ^ 22 ≤
        499 * 2813 * 10 * 1000000 * 2 ^ 2284 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 141 * 2254 * 1633219 * 64054489 * 1000 * 10000 * 29184045 ^ 22 ≤
          499 * 2813 * 10 * 1000000 * 2 ^ 590 := by decide +kernel
      calc 141 * 2254 * 1633219 * 64054489 * 1000 * 10000 * (29184045 ^ 22 * 2 ^ (77 * 22))
          = (141 * 2254 * 1633219 * 64054489 * 1000 * 10000 * 29184045 ^ 22) * 2 ^ 1694 := by ring
        _ ≤ (499 * 2813 * 10 * 1000000 * 2 ^ 590) * 2 ^ 1694 := Nat.mul_le_mul_right _ hs
        _ = 499 * 2813 * 10 * 1000000 * 2 ^ 2284 := by rw [mul_assoc, ← pow_add]
    have hn' : (141 : ℝ) * 2254 * 1633219 * 64054489 * 1000 * 10000 * (z_dec : ℝ) ^ 22 ≤
        499 * 2813 * 10 * 1000000 * (2 : ℝ) ^ 2284 := by exact_mod_cast hn
    linarith [show (141 * 2254 * 1633219 * 64054489 * (z_dec : ℝ) ^ 11) *
        (1000 * 10000 * (z_dec : ℝ) ^ 11) =
        141 * 2254 * 1633219 * 64054489 * 1000 * 10000 * (z_dec : ℝ) ^ 22 by ring]
  calc 141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 * K.w014017 * rad_dec
      ≤ 141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000 * K.w338779) * rad_dec := by
        have := z_dec_pos; have := rad_dec_pos; unfold k_sym_fine_dec; gcongr
    _ = (141 / 10 * (k_sym_fine_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000) * rad_dec) * K.w338779 := by ring
    _ ≤ (499 / 1000 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 499 / 1000 * u0_dec * K.w338779 := by ring

private theorem hmat_rad_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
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
    rw [show (21 : ℝ) * ((3380 : ℕ) : ℝ) * (z_dec : ℝ) ^ 11 * (1633219 / 1000000) *
        (64054489 / (2 : ℝ) ^ 2284) =
        (21 * 3380 * 1633219 * 64054489 * (z_dec : ℝ) ^ 11) /
          (1000000 * (2 : ℝ) ^ 2284) by push_cast; ring]
    rw [show (3 / 2 : ℝ) * (2813 / (10000 * (z_dec : ℝ) ^ 11)) =
        (3 * 2813) / (2 * 10000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 21 * 3380 * 1633219 * 64054489 * 2 * 10000 * z_dec ^ 22 ≤
        3 * 2813 * 1000000 * 2 ^ 2284 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 21 * 3380 * 1633219 * 64054489 * 2 * 10000 * 29184045 ^ 22 ≤
          3 * 2813 * 1000000 * 2 ^ 590 := by decide +kernel
      calc 21 * 3380 * 1633219 * 64054489 * 2 * 10000 * (29184045 ^ 22 * 2 ^ (77 * 22))
          = (21 * 3380 * 1633219 * 64054489 * 2 * 10000 * 29184045 ^ 22) * 2 ^ 1694 := by ring
        _ ≤ (3 * 2813 * 1000000 * 2 ^ 590) * 2 ^ 1694 := Nat.mul_le_mul_right _ hs
        _ = 3 * 2813 * 1000000 * 2 ^ 2284 := by rw [mul_assoc, ← pow_add]
    have hn' : (21 : ℝ) * 3380 * 1633219 * 64054489 * 2 * 10000 * (z_dec : ℝ) ^ 22 ≤
        3 * 2813 * 1000000 * (2 : ℝ) ^ 2284 := by exact_mod_cast hn
    linarith [show (21 * 3380 * 1633219 * 64054489 * (z_dec : ℝ) ^ 11) *
        (2 * 10000 * (z_dec : ℝ) ^ 11) =
        21 * 3380 * 1633219 * 64054489 * 2 * 10000 * (z_dec : ℝ) ^ 22 by ring]
  calc 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * K.w014017 * rad_dec
      ≤ 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000 * K.w338779) * rad_dec := by
        have := z_dec_pos; have := rad_dec_pos; unfold k_sym_dec; gcongr
    _ = (21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 *
          (1633219 / 1000000) * rad_dec) * K.w338779 := by ring
    _ ≤ (3 / 2 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 3 / 2 * u0_dec * K.w338779 := by ring

private theorem hlow_step_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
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
    rw [show (863 / 100 : ℝ) ^ 2 * (4201449022516347902 / (2 : ℝ) ^ 4578) *
        ((z_dec : ℝ) ^ 11) ^ 2 =
      (863 ^ 2 * 4201449022516347902 * (z_dec : ℝ) ^ 22) / (100 ^ 2 * (2 : ℝ) ^ 4578) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 863 ^ 2 * 4201449022516347902 * z_dec ^ 44 * 20000000 ^ 2 ≤
        100 ^ 2 * 2813 ^ 2 * 2 ^ 4578 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hsmall : 863 ^ 2 * 4201449022516347902 * 29184045 ^ 44 * 20000000 ^ 2 ≤
          100 ^ 2 * 2813 ^ 2 * 2 ^ 1190 := by decide +kernel
      calc 863 ^ 2 * 4201449022516347902 * (29184045 ^ 44 * 2 ^ (77 * 44)) * 20000000 ^ 2
          = (863 ^ 2 * 4201449022516347902 * 29184045 ^ 44 * 20000000 ^ 2) * 2 ^ 3388 := by ring
        _ ≤ (100 ^ 2 * 2813 ^ 2 * 2 ^ 1190) * 2 ^ 3388 := Nat.mul_le_mul_right _ hsmall
        _ = 100 ^ 2 * 2813 ^ 2 * 2 ^ 4578 := by rw [mul_assoc, ← pow_add]
    have hreal : (863 : ℝ) ^ 2 * 4201449022516347902 * (z_dec : ℝ) ^ 44 * 20000000 ^ 2 ≤
        100 ^ 2 * 2813 ^ 2 * (2 : ℝ) ^ 4578 := by exact_mod_cast hnat
    linarith [show (863 ^ 2 * 4201449022516347902 * (z_dec : ℝ) ^ 22) *
        (20000000 ^ 2 * (z_dec : ℝ) ^ 22) =
        863 ^ 2 * 4201449022516347902 * (z_dec : ℝ) ^ 44 * 20000000 ^ 2 by ring]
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

private theorem window_bound_dec {t Z : ℝ} (ht : 0 < t) (hl : 1280 ≤ Real.log t)
    (hz : 0 ≤ Z) (hp : Z ≤ 250 * Real.log t) :
    2 * 10 ^ 144 * Z ^ 72 ≤ t := by
  let x := Real.log t / 1280
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have px : 0 ≤ x := zero_le_one.trans hx
  have ex : 27 / 10 * x ≤ Real.exp x := by
    calc 27 / 10 * x ≤ Real.exp 1 * Real.exp (x - 1) :=
          mul_le_mul (by linarith only [Real.exp_one_gt_d9])
            (by simpa using Real.add_one_le_exp (x - 1)) px (Real.exp_pos _).le
      _ = Real.exp x := by rw [← Real.exp_add, show 1 + (x - 1) = x by ring]
  have ht' : Real.exp x ^ 1280 = t := by
    rw [← Real.exp_nat_mul, show (↑(1280 : ℕ) : ℝ) * x = Real.log t by dsimp [x]; ring,
      Real.exp_log ht]
  have a : 2 * (10 : ℝ) ^ 144 * 320000 ^ 72 ≤ (27 / 10 : ℝ) ^ 1280 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2 * (10 : ℕ) ^ 144 * 320000 ^ 72 * 10 ^ 1280 ≤ 27 ^ 1280 by
      decide +kernel)
  have b : Z ≤ 320000 * x := by dsimp [x]; linarith
  calc 2 * 10 ^ 144 * Z ^ 72 ≤ 2 * 10 ^ 144 * (320000 * x) ^ 72 := by gcongr
    _ = (2 * 10 ^ 144 * 320000 ^ 72) * x ^ 72 := by simp only [mul_pow, mul_assoc]
    _ ≤ (27 / 10 : ℝ) ^ 1280 * x ^ 1280 :=
        mul_le_mul a (pow_le_pow_right₀ hx (by decide)) (by positivity) (by positivity)
    _ = (27 / 10 * x) ^ 1280 := (mul_pow _ _ _).symm
    _ ≤ Real.exp x ^ 1280 := by gcongr
    _ = t := ht'

private theorem chooseHeight_dec {J : ℝ} (hi : (2 : ℝ) ^ 279926 ≤ J) :
    ∃ t : ℝ, Residue.SizesAt 123 J t ∧ t_min_dec ≤ t ∧
      10 ^ 108 * (2 * Real.log J + 4) ^ 58 * t ^ 123 ≤ J ∧
      544 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * (Q_dec : ℝ) ^ 11 * t ^ 122 ≤ J := by
  set J₀ : ℝ := (2 : ℝ) ^ 279926
  have hJ₀_pos : 0 < J₀ := by dsimp only [J₀]; positivity
  have pj : 0 < J := hJ₀_pos.trans_le hi
  set u : ℝ := Real.log J - Real.log J₀
  have hu0 : 0 ≤ u := sub_nonneg.2 (Real.log_le_log hJ₀_pos hi)
  have hexp_u : J₀ * Real.exp u = J := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_log pj, Real.exp_log hJ₀_pos, mul_div_cancel₀ _ hJ₀_pos.ne']
  have ht_min_pos : 0 < t_min_dec := by unfold t_min_dec r_t_dec; positivity
  let t : ℝ := t_min_dec * Real.exp (u / 124)
  have ht : 0 < t := mul_pos ht_min_pos (Real.exp_pos _)
  have ht_min : t_min_dec ≤ t :=
    le_mul_of_one_le_right ht_min_pos.le (Real.one_le_exp (div_nonneg hu0 (by norm_num)))
  have ht_pow : (2 : ℝ) ^ 2263 ≤ t_min_dec := by
    unfold t_min_dec r_t_dec
    rw [show (2263 : ℕ) = 22 + 2241 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hl_min : 1568 ≤ Real.log t_min_dec := by
    have h1 := Real.log_le_log (by positivity) ht_pow
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by
      linarith only [Real.log_two_gt_d9]
    linarith
  have hlog_t : Real.log t = Real.log t_min_dec + u / 124 := by
    dsimp only [t]
    rw [Real.log_mul ht_min_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hl : 1568 ≤ Real.log t := by linarith
  have hlogJ₀ : 2 * Real.log J₀ + 4 ≤ 388064 := by
    dsimp only [J₀]
    rw [Real.log_pow]
    push_cast
    have hlt : Real.log 2 ≤ 6931471808 / 10000000000 := by
      linarith only [Real.log_two_lt_d9]
    linarith
  have hlogJ_eq : Real.log J = Real.log J₀ + u := by dsimp only [u]; ring
  have p1 : 1 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ Real.log J₀ := Real.log_nonneg (by dsimp only [J₀]; exact one_le_pow₀ (by norm_num))
    linarith
  have p250 : 2 * Real.log J + 4 ≤ 250 * Real.log t := by linarith
  have hwin := window_bound_dec ht (by linarith : (1280 : ℝ) ≤ Real.log t)
    (zero_le_one.trans p1) p250
  have hcyc_exp : 2 * Real.log J + 4 ≤ 388064 * Real.exp (u / (124 * 60)) := by
    have h1 : 2 * Real.log J + 4 ≤ 388064 * (1 + u / (124 * 60)) := by linarith
    have h2 : 1 + u / (124 * 60) ≤ Real.exp (u / (124 * 60)) := by
      linarith [Real.add_one_le_exp (u / (124 * 60))]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have hmarg : 10 ^ 108 * (2 * Real.log J + 4) ^ 58 * t ^ 123 ≤ J := by
    have hcyc58 : (2 * Real.log J + 4) ^ 58 ≤ 388064 ^ 58 * Real.exp (u / 124) :=
      calc (2 * Real.log J + 4) ^ 58
          ≤ (388064 * Real.exp (u / (124 * 60))) ^ 58 :=
            pow_le_pow_left₀ (zero_le_one.trans p1) hcyc_exp 58
        _ = 388064 ^ 58 * (Real.exp (u / (124 * 60))) ^ 58 := mul_pow _ _ _
        _ = 388064 ^ 58 * Real.exp ((58 : ℕ) * (u / (124 * 60))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ 388064 ^ 58 * Real.exp (u / 124) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by push_cast; linarith)) (by positivity)
    have ht123 : t ^ 123 = t_min_dec ^ 123 * Real.exp (123 * (u / 124)) := by
      dsimp only [t]
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
    have hcert1 : (10 : ℝ) ^ 108 * 388064 ^ 58 * t_min_dec ^ 123 ≤ J₀ := by
      have ht123' : t_min_dec ^ 123 = (8204901 : ℝ) ^ 123 * (2 : ℝ) ^ 275643 := by
        have ht0 : t_min_dec = (8204901 : ℝ) * (2 : ℝ) ^ 2241 := by
          unfold t_min_dec r_t_dec; push_cast; rfl
        rw [ht0, mul_pow, ← pow_mul, show 2241 * 123 = (275643 : ℕ) by decide]
      dsimp only [J₀]
      rw [ht123', ← mul_assoc ((10 : ℝ) ^ 108 * 388064 ^ 58),
        show (279926 : ℕ) = 4283 + 275643 by decide, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show 10 ^ 108 * 388064 ^ 58 * 8204901 ^ 123 ≤ 2 ^ 4283 by decide +kernel)
    calc 10 ^ 108 * (2 * Real.log J + 4) ^ 58 * t ^ 123
        ≤ 10 ^ 108 * (388064 ^ 58 * Real.exp (u / 124)) *
            (t_min_dec ^ 123 * Real.exp (123 * (u / 124))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcyc58 (by positivity))
            ht123.le (by positivity) (by positivity)
      _ = (10 ^ 108 * 388064 ^ 58 * t_min_dec ^ 123) *
            (Real.exp (u / 124) * Real.exp (123 * (u / 124))) := by ring
      _ = (10 ^ 108 * 388064 ^ 58 * t_min_dec ^ 123) * Real.exp u := by
          rw [← Real.exp_add, show u / 124 + 123 * (u / 124) = u by ring]
      _ ≤ J₀ * Real.exp u := mul_le_mul_of_nonneg_right hcert1 (Real.exp_pos _).le
      _ = J := hexp_u
  have hhlvl : 544 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * (Q_dec : ℝ) ^ 11 * t ^ 122 ≤ J := by
    have hcyc60 : (2 * Real.log J + 4) ^ 60 ≤ 388064 ^ 60 * Real.exp (u / 124) :=
      calc (2 * Real.log J + 4) ^ 60
          ≤ (388064 * Real.exp (u / (124 * 60))) ^ 60 :=
            pow_le_pow_left₀ (zero_le_one.trans p1) hcyc_exp 60
        _ = 388064 ^ 60 * (Real.exp (u / (124 * 60))) ^ 60 := mul_pow _ _ _
        _ = 388064 ^ 60 * Real.exp (u / 124) := by
            rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have ht122 : t ^ 122 ≤ t_min_dec ^ 122 * Real.exp (123 * (u / 124)) := by
      dsimp only [t]
      rw [mul_pow, ← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by push_cast; linarith)) (by positivity)
    have hcert2 : (544 : ℝ) * 10 ^ 108 * 388064 ^ 60 * (Q_dec : ℝ) ^ 11 *
        t_min_dec ^ 122 ≤ J₀ := by
      have hQ11 : (Q_dec : ℝ) ^ 11 = (29184045 : ℝ) ^ 22 * (2 : ℝ) ^ 1694 := by
        have hQ : (Q_dec : ℝ) = (29184045 : ℝ) ^ 2 * (2 : ℝ) ^ 154 := by
          unfold Q_dec z_dec; push_cast; ring
        rw [hQ, mul_pow, ← pow_mul, ← pow_mul,
          show 2 * 11 = (22 : ℕ) by decide, show 154 * 11 = (1694 : ℕ) by decide]
      have ht122' : t_min_dec ^ 122 = (8204901 : ℝ) ^ 122 * (2 : ℝ) ^ 273402 := by
        have ht0 : t_min_dec = (8204901 : ℝ) * (2 : ℝ) ^ 2241 := by
          unfold t_min_dec r_t_dec; push_cast; rfl
        rw [ht0, mul_pow, ← pow_mul, show 2241 * 122 = (273402 : ℕ) by decide]
      have rearr : ∀ (a b c d e : ℝ), a * (b * c) * (d * e) = (a * b * d) * (c * e) :=
        fun _ _ _ _ _ => by ring
      dsimp only [J₀]
      rw [hQ11, ht122', rearr, ← pow_add (2 : ℝ) 1694 273402,
        show 1694 + 273402 = (275096 : ℕ) by decide,
        show (279926 : ℕ) = 4830 + 275096 by decide, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show 544 * 10 ^ 108 * 388064 ^ 60 * 29184045 ^ 22 * 8204901 ^ 122 ≤
        2 ^ 4830 by decide +kernel)
    calc 544 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * (Q_dec : ℝ) ^ 11 * t ^ 122
        ≤ 544 * 10 ^ 108 * (388064 ^ 60 * Real.exp (u / 124)) *
            (Q_dec : ℝ) ^ 11 * (t_min_dec ^ 122 * Real.exp (123 * (u / 124))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcyc60 (by positivity))
              (by have := Q_dec_pos; positivity))
            ht122 (by positivity) (by have := Q_dec_pos; positivity)
      _ = (544 * 10 ^ 108 * 388064 ^ 60 * (Q_dec : ℝ) ^ 11 * t_min_dec ^ 122) *
            (Real.exp (u / 124) * Real.exp (123 * (u / 124))) := by ring
      _ = (544 * 10 ^ 108 * 388064 ^ 60 * (Q_dec : ℝ) ^ 11 * t_min_dec ^ 122) *
            Real.exp u := by
          rw [← Real.exp_add, show u / 124 + 123 * (u / 124) = u by ring]
      _ ≤ J₀ * Real.exp u := mul_le_mul_of_nonneg_right hcert2 (Real.exp_pos _).le
      _ = J := hexp_u
  have hj123 : t ^ 123 ≤ J := by
    refine le_trans ?_ hmarg
    have hc1 : (1 : ℝ) ≤ 10 ^ 108 * (2 * Real.log J + 4) ^ 58 := by
      have : (1 : ℝ) ≤ (2 * Real.log J + 4) ^ 58 := one_le_pow₀ p1
      linarith
    exact le_mul_of_one_le_left (by positivity) hc1
  refine ⟨t, ⟨ht, by linarith, hj123, hwin, Real.le_sqrt_of_sq_le (le_trans ?_ hwin)⟩,
    ht_min, hmarg, hhlvl⟩
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ p1 (by decide)) (by positivity) (by positivity)

private theorem t_prec_dec {t : ℝ} (ht : t_min_dec ≤ t) :
    1073741824 * (Q_dec : ℝ) ^ 33 ≤ t ^ 3 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 3)
  have hnat : 1073741824 * Q_dec ^ 33 ≤ (r_t_dec * 2 ^ 2241) ^ 3 := by
    have hQ : Q_dec ≤ 2 ^ 204 := (Q_dec_bounds).2
    calc 1073741824 * Q_dec ^ 33 ≤ 1073741824 * (2 ^ 204) ^ 33 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 33)
      _ ≤ (r_t_dec * 2 ^ 2241) ^ 3 := by unfold r_t_dec; decide +kernel
  have hreal : (1073741824 : ℝ) * (Q_dec : ℝ) ^ 33 ≤ ((r_t_dec : ℝ) * (2 : ℝ) ^ 2241) ^ 3 := by
    exact_mod_cast hnat
  simpa only [t_min_dec] using hreal

private theorem t_H_dec {t : ℝ} (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    3201 / t ≤ 1 / (2 * (Q_dec : ℝ) ^ 11) := by
  have hQ := Q_dec_pos
  rw [div_le_div_iff₀ ht0 (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht zero_le_one)
  rw [one_mul]
  have hnat : 3201 * (2 * Q_dec ^ 11) ≤ r_t_dec * 2 ^ 2241 := by
    have hQ204 : Q_dec ≤ 2 ^ 204 := (Q_dec_bounds).2
    calc 3201 * (2 * Q_dec ^ 11) ≤ 3201 * (2 * (2 ^ 204) ^ 11) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ204 11))
      _ ≤ r_t_dec * 2 ^ 2241 := by unfold r_t_dec; decide +kernel
  have hreal : (3201 : ℝ) * (2 * (Q_dec : ℝ) ^ 11) ≤ (r_t_dec : ℝ) * (2 : ℝ) ^ 2241 := by
    exact_mod_cast hnat
  simpa only [t_min_dec] using hreal

private theorem t_small_gap_dec {A : v746865} {d : v622112 A} {S : w361980 d 2}
    {J t h_lvl : ℝ} (hb : BudgetAt S 51 J t h_lvl) (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    C_gap_dec * (16 * S.w199728) ≤ 71 / 100 * (S.lam : ℝ) * eps_dec := by
  have h199 := hb.w199728.2
  have htwo : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
  rw [htwo] at h199
  have ht2 : (32 * 79209 * 100 : ℝ) / (1000 * 71 * eps_dec) ≤ t ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 2)
    unfold eps_dec
    rw [show (1000 : ℝ) * 71 * (4201449022516347902 / (2 : ℝ) ^ 4578) =
      (1000 * 71 * 4201449022516347902) / (2 : ℝ) ^ 4578 by ring]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hnat : 32 * 79209 * 100 * 2 ^ 4578 ≤
        (r_t_dec * 2 ^ 2241) ^ 2 * (1000 * 71 * 4201449022516347902) := by
      unfold r_t_dec
      rw [mul_pow, ← pow_mul]
      have hs : 32 * 79209 * 100 * 2 ^ 96 ≤
          8204901 ^ 2 * (1000 * 71 * 4201449022516347902) := by decide +kernel
      calc 32 * 79209 * 100 * 2 ^ 4578 = (32 * 79209 * 100 * 2 ^ 96) * 2 ^ 4482 := by ring
        _ ≤ (8204901 ^ 2 * (1000 * 71 * 4201449022516347902)) * 2 ^ 4482 :=
            Nat.mul_le_mul_right _ hs
        _ = 8204901 ^ 2 * 2 ^ (2241 * 2) * (1000 * 71 * 4201449022516347902) := by ring
    have hreal : (32 * 79209 * 100 : ℝ) * (2 : ℝ) ^ 4578 ≤
        ((r_t_dec : ℝ) * (2 : ℝ) ^ 2241) ^ 2 * (1000 * 71 * 4201449022516347902) := by
      exact_mod_cast hnat
    simpa only [t_min_dec] using hreal
  have hfrac : 32 * C_gap_dec / t ^ 2 ≤ 71 / 100 * eps_dec := by
    rw [div_le_iff₀ (pow_pos ht0 2)]
    rw [div_le_iff₀ (mul_pos (by norm_num) eps_dec_pos)] at ht2
    unfold C_gap_dec
    linarith
  calc C_gap_dec * (16 * S.w199728)
      ≤ C_gap_dec * (16 * (2 * (S.lam : ℝ) / t ^ 2)) := by
        unfold C_gap_dec; gcongr
    _ = (32 * C_gap_dec / t ^ 2) * (S.lam : ℝ) := by ring
    _ ≤ (71 / 100 * eps_dec) * (S.lam : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac S.lam.coe_nonneg
    _ = 71 / 100 * (S.lam : ℝ) * eps_dec := by ring

private theorem t_err_gap_dec {L t : ℝ} (hL : 0 < L) (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    2 * ((L * (130 / t ^ 3)) / (71 / 10000 * L * eps_dec)) ^ 2 ≤ eps_dec / 25 := by
  have heq : (L * (130 / t ^ 3)) / (71 / 10000 * L * eps_dec) =
      1300000 / (71 * t ^ 3 * eps_dec) := by
    have := hL.ne'; have := ht0.ne'; have := eps_dec_pos.ne'
    field_simp; ring
  rw [heq, div_pow, mul_div_assoc',
    div_le_div_iff₀ (by have := eps_dec_pos; positivity) (by norm_num)]
  have ht6 : (2 * 1300000 ^ 2 * 25 : ℝ) ≤ (71 * t ^ 3 * eps_dec) ^ 2 * eps_dec := by
    have ht_pow : t_min_dec ^ 6 ≤ t ^ 6 :=
      pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 6
    calc (2 * 1300000 ^ 2 * 25 : ℝ)
        ≤ 71 ^ 2 * t_min_dec ^ 6 * eps_dec ^ 3 := by
          unfold eps_dec
          rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
          have hnat : 2 * 1300000 ^ 2 * 25 * (2 ^ 4578) ^ 3 ≤
              71 ^ 2 * (r_t_dec * 2 ^ 2241) ^ 6 * 4201449022516347902 ^ 3 := by
            unfold r_t_dec
            rw [mul_pow, ← pow_mul, ← pow_mul]
            have hs : 2 * 1300000 ^ 2 * 25 * 2 ^ 288 ≤
                71 ^ 2 * 8204901 ^ 6 * 4201449022516347902 ^ 3 := by decide +kernel
            calc 2 * 1300000 ^ 2 * 25 * 2 ^ (4578 * 3)
                = (2 * 1300000 ^ 2 * 25 * 2 ^ 288) * 2 ^ 13446 := by ring
              _ ≤ (71 ^ 2 * 8204901 ^ 6 * 4201449022516347902 ^ 3) * 2 ^ 13446 :=
                  Nat.mul_le_mul_right _ hs
              _ = 71 ^ 2 * (8204901 ^ 6 * 2 ^ (2241 * 6)) * 4201449022516347902 ^ 3 := by ring
          have hreal : (2 * 1300000 ^ 2 * 25 : ℝ) * ((2 : ℝ) ^ 4578) ^ 3 ≤
              71 ^ 2 * ((r_t_dec : ℝ) * (2 : ℝ) ^ 2241) ^ 6 * 4201449022516347902 ^ 3 := by
            exact_mod_cast hnat
          simpa only [t_min_dec] using hreal
      _ ≤ 71 ^ 2 * t ^ 6 * eps_dec ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_pow (by norm_num))
            (pow_nonneg eps_dec_pos.le 3)
      _ = (71 * t ^ 3 * eps_dec) ^ 2 * eps_dec := by ring
  linarith

private theorem queryParams_dec {A : v746865} {d : v622112 A} {S : w361980 d 2}
    {J t h_lvl : ℝ} (p : ParamsDec S J t Q_dec h_lvl) (ht : t_min_dec ≤ t) :
    QueryParams (Levels.frame S J t Q_dec) k_sym_dec k_sym_fine_dec w_single_dec sqrt_ws_dec
      u0_dec ((Levels.frame S J t Q_dec).w014017 * (130 / t ^ 3))
      (1 / (Q_dec : ℝ) ^ 11) rad_dec eps_dec C_gap_dec := by
  let K := Levels.frame S J t Q_dec
  have hU : ValidBase K := p.validBase
  have hz := z_dec_pos
  have hQ := Q_dec_pos
  have ht0 := p.ht.pos
  have hQ_eq : K.Q = Q_dec := rfl
  refine
    { hu0_pos := u0_dec_pos
      hmat_u0 := by
        unfold u0_dec
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : (4 * sqrt_ws_dec + 3240) * 2813 ≤ 10000 * z_dec ^ 11 := by
          unfold sqrt_ws_dec z_dec; decide +kernel
        have h' : ((4 * sqrt_ws_dec + 3240 : ℕ) : ℝ) * 2813 ≤ 10000 * (z_dec : ℝ) ^ 11 := by
          exact_mod_cast this
        linarith
      hu0_sigma := by
        have hq60 : (Q_dec : ℝ) ^ 60 ≤ K.w014017 := hU.w212723
        have hσ : (Q_dec : ℝ) ^ 60 / 2 ≤ K.w338779 := by
          linarith [hq60, hU.w797536.1, hU.w355061]
        calc (4000 : ℝ) ≤ u0_dec * ((Q_dec : ℝ) ^ 60 / 2) := by
              unfold u0_dec Q_dec
              push_cast
              rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
              have : 4000 * (10000 * z_dec ^ 11 * 2) ≤ 2813 * (z_dec ^ 2) ^ 60 := by
                have hz1 : 4000 * 20000 ≤ 2813 * z_dec := by unfold z_dec; decide +kernel
                have hz2 : z_dec ^ 12 ≤ z_dec ^ 120 :=
                  Nat.pow_le_pow_right (by unfold z_dec; decide) (by decide)
                calc 4000 * (10000 * z_dec ^ 11 * 2)
                    = (4000 * 20000) * z_dec ^ 11 := by ring
                  _ ≤ (2813 * z_dec) * z_dec ^ 11 := Nat.mul_le_mul_right _ hz1
                  _ = 2813 * z_dec ^ 12 := by ring
                  _ ≤ 2813 * z_dec ^ 120 := Nat.mul_le_mul_left _ hz2
                  _ = 2813 * (z_dec ^ 2) ^ 60 := by rw [← pow_mul]
              exact_mod_cast this
          _ ≤ u0_dec * K.w338779 := mul_le_mul_of_nonneg_left hσ u0_dec_pos.le
      hH_le := le_rfl
      hS_u0 := by
        rw [hQ_eq]
        have h1 : (61 * (667 / 250) : ℝ) / (Q_dec : ℝ) ^ 11 =
            (61 * (667 / 250)) / ((z_dec : ℝ) ^ 11) ^ 2 := by
          unfold Q_dec; push_cast
          congr 1; ring
        have h2 : 3240 * (635 / 1000) * u0_dec ^ 2 =
            (3240 * (635 / 1000) * (2813 ^ 2 / 10000 ^ 2)) / ((z_dec : ℝ) ^ 11) ^ 2 := by
          unfold u0_dec
          rw [div_pow, mul_pow, ← div_div (2813 ^ 2 : ℝ), mul_div_assoc' (3240 * (635 / 1000))]
        rw [h1, h2]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      hk3 := k_sym_hk3
      hw_q9 := w_single_q9
      hw_sqrt := w_single_sqrt
      hrad_pos := rad_dec_pos
      hC := by unfold C_gap_dec; norm_num
      hε_pos := eps_dec_pos
      hq60_ε := by
        rw [hQ_eq]; unfold eps_dec
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (2 : ℝ) ^ 203 ≤ Q_dec := by exact_mod_cast (Q_dec_bounds).1
        calc 1 * (2 : ℝ) ^ 4578 ≤ 4201449022516347902 * ((2 : ℝ) ^ 203) ^ 60 := by
              rw [one_mul, ← pow_mul]
              exact le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 4578 ≤ 203 * 60))
                (le_mul_of_one_le_left (by positivity) (by norm_num))
          _ ≤ 4201449022516347902 * (Q_dec : ℝ) ^ 60 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 60) (by norm_num)
      hq22_u0 := by
        rw [hQ_eq]; unfold u0_dec Q_dec
        push_cast
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 * (1000 * (10000 * z_dec ^ 11)) ≤ 2813 * (z_dec ^ 2) ^ 22 := by
          have h1 : 10000000 ≤ 2813 * z_dec := by unfold z_dec; decide +kernel
          have h2 : z_dec ^ 12 ≤ z_dec ^ 44 :=
            Nat.pow_le_pow_right (by unfold z_dec; decide) (by decide)
          calc 1 * (1000 * (10000 * z_dec ^ 11)) = 10000000 * z_dec ^ 11 := by ring
            _ ≤ (2813 * z_dec) * z_dec ^ 11 := Nat.mul_le_mul_right _ h1
            _ = 2813 * z_dec ^ 12 := by ring
            _ ≤ 2813 * z_dec ^ 44 := Nat.mul_le_mul_left _ h2
            _ = 2813 * (z_dec ^ 2) ^ 22 := by rw [← pow_mul]
        exact_mod_cast this
      hq10_u0 := by
        rw [hQ_eq]; unfold u0_dec Q_dec
        push_cast
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 60 * (2000 * (10000 * z_dec ^ 11)) ≤ 2813 * (z_dec ^ 2) ^ 10 := by
          have h1 : 1200000000 ≤ 2813 * z_dec ^ 9 := by unfold z_dec; decide +kernel
          calc 60 * (2000 * (10000 * z_dec ^ 11)) = 1200000000 * z_dec ^ 11 := by ring
            _ ≤ (2813 * z_dec ^ 9) * z_dec ^ 11 := Nat.mul_le_mul_right _ h1
            _ = 2813 * (z_dec ^ 2) ^ 10 := by ring
        exact_mod_cast this
      hsmall_gap := by
        change C_gap_dec * (16 * S.w199728) ≤ 71 / 100 * (S.lam : ℝ) * eps_dec
        exact t_small_gap_dec p.num ht0 ht
      hexp_gap := hexp_gap_dec
      herr_gap := t_err_gap_dec hU.w355061 ht0 ht
      hrow_rad := hrow_rad_dec
      hup_k := hup_k_dec hU rfl
      hup_rad := hup_rad_dec hU rfl
      hmat_rad := hmat_rad_dec hU rfl
      hlow_step := hlow_step_dec hU rfl }

end ConcreteParameters

section WindowTransferDec

private theorem rate_dec {T : w673368} {a₀ : T.V → ℝ} {e : ℝ}
    {len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ}
    {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1 / 1001) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (w689164.map (w300223 e) x) (w689164.map (w300223 e) x'))
    (h : w903476 (w405816 e T) (fun v => (1 - e) * a₀ v - e) len dp 0 η) :
    w903476 T a₀ (fun x x' => F * len (x.map (w300223 e)) (x'.map (w300223 e)))
      dp (1001 / 1000 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [w559550] at h₀
  have h₁ : ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans
      (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g *
        (len ((v466245 a₀ r).map (w300223 e)) f.P +
          len ((v466245 a₀ r).map (w300223 e))
            (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (F * len ((v466245 a₀ r).map (w300223 e)) (f.P.map (w300223 e)) +
          F * len ((v466245 a₀ r).map (w300223 e))
            (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (v466245 a₀ r) (r.K T.o)
  change F * ((((w932840 e r).pl.map fun f => dp r.z f.ϖ * f.g).sum -
      ((1 - e) * r.γ + e) - 0) *
    len ((v466245 a₀ r).map (w300223 e)) ((r.K T.o).map (w300223 e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]) h₄

private theorem send_valid_dec {T : w673368} {k k_sym k_sym_fine : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    {xs : List (Arithmetic.Query T)}
    (small : ∀ x ∈ xs, x.v783589 (Charts.TightAllowed T k))
    (adm : ∀ v, a.v732368 (w374670 a.q a.w734448 y e v)) :
    ∀ x ∈ xs.map (·.map (sendDec a y e)), x.v783589 a.w736792 := by
  intro x h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  exact w689164.v783589.v011456 (q := fun i => a.w736792 (sendDec a y e i))
    (q' := a.w736792) (g := fun i => .atom (sendDec a y e i))
    (fun _ h => h) ((small z hz).mono (fun i hi => ⟨adm i.y.1, ⟨hi.1.1, hi.1.2.1⟩, hi.2⟩))

private theorem send_width_sq_dec {T : w673368} {k_sym k_sym_fine : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    {xs : List (Arithmetic.Query T)}
    (le : (xs.map w756867).sum ≤ K.Q ^ 2) :
    ((xs.map (·.map (sendDec a y e))).map w756867).sum ≤ K.Q ^ 2 := by
  simpa only [List.map_map, Function.comp_def, w935253] using le

private theorem framed_eval_dec {k_sym k_sym_fine : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K Window.adjusted.dep Window.adjusted.τ k_sym k_sym_fine}
    {y y' : Window.adjusted.V → Window.adjusted.ι → ℤ}
    {e : Window.adjusted.V → Window.adjusted.ι → ℕ}
    {P : Nat.Primes} [NeZero ((P : ℕ) ^ 2)]
    (Z : G.w536022 Window.adjusted.dep → w080701.w131897 → ZMod ((P : ℕ) ^ 2))
    (unit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ 2)))
    (le : ∀ v i, e v i ≤ a.w734448 i)
    (lift : ∀ v, w093809 a.q (((P : ℕ) : ℤ) ^ 2) (y v) (e v) (y' v))
    (x : Arithmetic.Query Window.adjusted) :
    (x.map (sendDec a y e)).eval (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P Z) =
    (x.map (G.v995607.map (fun v : w541061.w300491 Window.adjusted =>
      Arithmetic.sites Window.adjusted (P : ℕ) y' v.1))).eval
      (G.w616971 (K.level.w530544 P) (w900112 a.q a.w734448 0 Z) K.w338779) := by
  induction x with
  | atom i =>
    exact congrArg
      (fun U => (K.level.w530544 P U (G.wt Window.adjusted.dep i.s i.t)).step (i.β * K.w338779))
      (Arithmetic.operators (T := Window.adjusted) _ le unit lift Z i.y.1).symm
  | sup _ _ ih1 ih2 => exact congrArg₂ (· ⊔ ·) ih1 ih2
  | inf _ _ ih1 ih2 => exact congrArg₂ (· ⊓ ·) ih1 ih2

private def componentsDec :
    (Ambient.Axis ⊕ {i : Ambient.Axis // Ambient.depth i = 2}) ≃
      G.w036615 Window.adjusted.dep where
  toFun := Sum.elim Ambient.fst (fun i => Ambient.snd i.1 i.2)
  invFun := fun
    | ⟨(i, 0), _⟩ => .inl i
    | ⟨(i, _ + 1), h⟩ => .inr ⟨i, by
        change _ + 1 < Ambient.depth i at h
        have := Ambient.depth_le i; omega⟩
  left_inv := by rintro (i | ⟨i, h⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨i, _ | j⟩, h⟩
    · rfl
    · change j + 1 < Ambient.depth i at h
      have : j = 0 := by have := Ambient.depth_le i; omega
      subst j; rfl

private theorem tau_cub_window :
    ∑ β : w036615 Window.adjusted.dep,
      (Window.adjusted.τ (G.w036615.v153197 β) : ℝ) ^ 3 ≤ 309 / 25 := by
  rw [← Equiv.sum_comp componentsDec, Fintype.sum_sum_type]
  have heq1 : ∀ i : Ambient.Axis,
      (Window.adjusted.τ (G.w036615.v153197 (componentsDec (.inl i))) : ℝ) ^ 3 =
        (Window.unit i : ℝ) ^ 3 / (38500000 : ℝ) ^ 3 := fun i => by
    change (Window.rowPrice i) ^ 3 = _
    unfold Window.rowPrice
    rw [div_pow]
  have heq2 : ∀ i : {i : Ambient.Axis // Ambient.depth i = 2},
      (Window.adjusted.τ (G.w036615.v153197 (componentsDec (.inr i))) : ℝ) ^ 3 =
        (Window.unit i.1 : ℝ) ^ 3 / (38500000 : ℝ) ^ 3 := fun i => by
    change (Window.rowPrice i.1) ^ 3 = _
    unfold Window.rowPrice
    rw [div_pow]
  simp_rw [heq1, heq2, ← Finset.sum_div, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hnat : ((∑ i : Ambient.Axis, Window.unit i ^ 3) +
      (∑ i : {i : Ambient.Axis // Ambient.depth i = 2}, Window.unit i.1 ^ 3)) * 25 ≤
      309 * 38500000 ^ 3 := by
    decide +kernel
  have hreal : (((∑ i : Ambient.Axis, Window.unit i ^ 3) +
      (∑ i : {i : Ambient.Axis // Ambient.depth i = 2}, Window.unit i.1 ^ 3) : ℕ) : ℝ) * 25 ≤
      309 * (38500000 : ℝ) ^ 3 := by
    exact_mod_cast hnat
  push_cast at hreal
  exact hreal

private theorem isSupOnly_w213154 {T : w673368} (w : T.V) (ws : List T.V)
    (U : Finset T.ι) (c e : ℝ) :
    Charts.isSupOnly ((w213154 w ws U c).map (w300223 e)) = true := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    change (true && Charts.isSupOnly ((w213154 w vs U c).map (w300223 e))) = true
    rw [ih]; rfl

private theorem graph_P_supOnly : Charts.isSupOnly Window.graph.f.P = true :=
  isSupOnly_w213154 (T := Window.adjusted) (.node Rule.first) Rule.others
    Finset.univ (41881 / 10000 * Window.e) Window.e

private theorem tightExpr_w213154 {T : w673368} (w : T.V) (ws : List T.V)
    (U : Finset T.ι) (c e : ℝ) :
    Charts.TightExpr T ((w213154 w ws U c).map (w300223 e)) := by
  induction ws with
  | nil => trivial
  | cons v vs ih => exact ⟨trivial, ih⟩

private theorem graph_P_tight : Charts.TightExpr Window.adjusted Window.graph.f.P :=
  tightExpr_w213154 (T := Window.adjusted) (.node Rule.first) Rule.others
    Finset.univ (41881 / 10000 * Window.e) Window.e

private theorem graph_ω1 :
    ∃ β : G.w036615 Window.adjusted.dep,
      1 ≤ Window.graph.r.ω (G.w036615.v153197 β) := by
  refine ⟨Ambient.fst .W, ?_⟩
  apply NNReal.coe_le_coe.mp
  change (1 : ℝ) ≤ Window.rowPrice .W
  norm_num [Window.rowPrice, Window.unit]

private def c_eta_num : ℕ :=
  9153954468239283866724088682674685517909910407263395241181949150609178508851

private def eta_dec : ℝ := ((c_eta_num : ℝ) / 740000) * u0_dec

private theorem graph_P_count : w756867 Window.graph.f.P = Bridge.nodeCount := by
  change w756867 (Window.combined.map (w300223 Window.e)) = Bridge.nodeCount
  rw [w935253, Window.combined_count]

private theorem graph_fg_le : Window.graph.f.g ≤ 1 / 296 := by
  change (1 - Window.e) * Window.price ≤ 1 / 296
  norm_num [Window.e, Window.price]

private theorem graph_diff_le {y : Window.table.V → Window.table.ι → ℤ} {J : ℝ}
    (hgoal : v023688 (y .goal .W) / J = 99999 / 100000) :
    |Arithmetic.costs Window.adjusted y J Window.graph.r.z Window.graph.f.ϖ *
      Window.graph.f.g - Window.graph.r.γ| ≤ 1 / 20000 := by
  change |v023688 (y .goal .W) / J * ((1 - Window.e) * Window.price) -
    ((1 - Window.e) * Window.gamma + Window.e)| ≤ 1 / 20000
  rw [hgoal]
  norm_num [Window.e, Window.price, Window.gamma]

private theorem split_pay_dec :
    (((84 * w756867 Window.graph.f.P + 1000 : ℕ) : ℝ) * (1 / 2 * u0_dec) +
        ((33 * w756867 Window.graph.f.P + 600 : ℕ) : ℝ) *
          (636 / 1000 * u0_dec + 1 / 1000 * u0_dec) +
        8050 * u0_dec + (liouWidth sqrt_ws_dec : ℝ) * u0_dec) / Window.Broad.s.base.N +
      (1 / 20000 : ℝ) * (((33 * w756867 Window.graph.f.P + 377 : ℕ) : ℝ) * (1299 * u0_dec)) +
      (1 / 296 : ℝ) * (((33 * w756867 Window.graph.f.P + 459 : ℕ) : ℝ) * (1299 * u0_dec)) ≤
    eta_dec := by
  rw [graph_P_count, Window.Broad.width]
  unfold eta_dec
  have heq : ((((84 * Bridge.nodeCount + 1000 : ℕ) : ℝ) * (1 / 2) +
        ((33 * Bridge.nodeCount + 600 : ℕ) : ℝ) * (637 / 1000) +
        8050 + (liouWidth sqrt_ws_dec : ℝ)) / (1 / 7) +
      (1 / 20000 : ℝ) * (((33 * Bridge.nodeCount + 377 : ℕ) : ℝ) * 1299) +
      (1 / 296 : ℝ) * (((33 * Bridge.nodeCount + 459 : ℕ) : ℝ) * 1299)) ≤
      (c_eta_num : ℝ) / 740000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 740000)]
    have hnat : 7 * ((84 * Bridge.nodeCount + 1000) * 500 +
          (33 * Bridge.nodeCount + 600) * 637 +
          (8050 + liouWidth sqrt_ws_dec) * 1000) * 740 +
        (33 * Bridge.nodeCount + 377) * 1299 * 37 +
        (33 * Bridge.nodeCount + 459) * 1299 * 2500 ≤ c_eta_num := by
      unfold liouWidth matWidth sqrt_ws_dec c_eta_num; decide +kernel
    have hreal : (7 : ℝ) * (((84 * Bridge.nodeCount + 1000 : ℕ) : ℝ) * 500 +
          ((33 * Bridge.nodeCount + 600 : ℕ) : ℝ) * 637 +
          (8050 + (liouWidth sqrt_ws_dec : ℝ)) * 1000) * 740 +
        ((33 * Bridge.nodeCount + 377 : ℕ) : ℝ) * 1299 * 37 +
        ((33 * Bridge.nodeCount + 459 : ℕ) : ℝ) * 1299 * 2500 ≤ c_eta_num := by
      exact_mod_cast hnat
    linarith
  have hmul := mul_le_mul_of_nonneg_right heq u0_dec_pos.le
  linarith

private theorem window_pay_dec :
    Window.Broad.F * eta_dec ≤ (1 - Window.e) * (111 / 500 * Window.e) := by
  unfold Window.Broad.F eta_dec u0_dec Window.e
  have hz := z_dec_pos
  rw [show ((Volume.factor 60 Window.Broad.D : ℕ) : ℝ) *
      (((c_eta_num : ℝ) / 740000) * (2813 / (10000 * (z_dec : ℝ) ^ 11))) =
      (((Volume.factor 60 Window.Broad.D : ℕ) : ℝ) * c_eta_num * 2813) /
        (7400000000 * (z_dec : ℝ) ^ 11) by ring]
  rw [show (1 - (1 / 197410 : ℝ)) * (111 / 500 * (1 / 197410 : ℝ)) =
      (197409 * 111 : ℝ) / (500 * 197410 ^ 2) by norm_num]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show Volume.factor 60 Window.Broad.D * c_eta_num * 2813 *
      (500 * 197410 ^ 2) ≤ 197409 * 111 * (7400000000 * z_dec ^ 11) by
    unfold Volume.factor Window.Broad.D c_eta_num z_dec; decide +kernel)

private theorem bounded_dec :
    Arithmetic.Bounded Window.adjusted Window.Broad.s.base Bridge.scale :=
  Window.size le_rfl Window.Broad.A_upper Window.Broad.ε_upper
    Window.Broad.N_upper Window.Broad.N_lower

private theorem gridRondo123 {J t : ℝ} (r : Residue.SizesAt 123 J t)
    (hQ : 100 ≤ Q_dec) (h : 1073741824 * (Q_dec : ℝ) ^ 33 ≤ t ^ 3) :
    (∀ z ∈ w799146 J t Q_dec, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (2 : ℝ) * (w799146 J t Q_dec).card ≤ t ^ 3 := by
  have j := r.Jpos
  have q : (100 : ℝ) ≤ Q_dec := by exact_mod_cast hQ
  have one : (1 : ℝ) ≤ Q_dec := by linarith
  have small : 8 * t ^ 2 ≤ J := by
    calc 8 * t ^ 2 ≤ t * t ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) r.huge) (sq_nonneg _)
      _ = t ^ 3 := by ring
      _ ≤ J := (pow_le_pow_right₀ r.one (by decide : 3 ≤ 123)).trans r.height
  have h12 : 100 ≤ (Q_dec : ℝ) ^ 12 := q.trans (le_self_pow₀ one (by decide))
  have h11 : 100 ≤ (Q_dec : ℝ) ^ 11 := q.trans (le_self_pow₀ one (by decide))
  have a := div_le_div_of_nonneg_left j.le (by norm_num) h12
  have b := div_le_div_of_nonneg_left j.le (by norm_num) h11
  constructor
  · intro z hz
    simp only [w799146, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    have step : (i : ℝ) * (J / (Q_dec : ℝ) ^ 11) ≤ J + J / (Q_dec : ℝ) ^ 11 := by
      have le : (i : ℝ) ≤ (Q_dec : ℝ) ^ 11 + 1 := by exact_mod_cast (show i ≤ Q_dec ^ 11 + 1 by omega)
      refine (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ J / (Q_dec : ℝ) ^ 11)).trans_eq ?_
      rw [add_mul, mul_div_cancel₀ _ (by positivity), one_mul]
    unfold w227886
    constructor
    · linarith only [sq_nonneg t, show 0 ≤ J / (Q_dec : ℝ) ^ 12 by positivity,
        show 0 ≤ (i : ℝ) * (J / (Q_dec : ℝ) ^ 11) by positivity]
    · linarith only [step, small, a, b, j]
  · have hc : (w799146 J t Q_dec).card ≤ Q_dec ^ 11 + 3 := by
      have := (Finset.card_image_le (s := Finset.range (Q_dec ^ 11 + 2))
        (f := fun i : ℕ => w227886 J t Q_dec + i * (J / (Q_dec : ℝ) ^ 11))).trans_eq
        (Finset.card_range _)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hc' : ((w799146 J t Q_dec).card : ℝ) ≤ 2 * (Q_dec : ℝ) ^ 11 :=
      (Nat.cast_le.2 hc).trans (by push_cast; linarith)
    calc 100 * (2 : ℝ) * (w799146 J t Q_dec).card
        ≤ 100 * (2 : ℝ) * (2 * (Q_dec : ℝ) ^ 11) := by gcongr
      _ ≤ 1073741824 * (Q_dec : ℝ) ^ 33 := by
          linarith only [h11, pow_le_pow_right₀ one (by decide : 11 ≤ 33)]
      _ ≤ t ^ 3 := h

private theorem required_dec {A : v746865} {d : v622112 A} {S : w361980 d 2} {J t : ℝ}
    (p : ParamsDec S J t Q_dec (1 / (32 * (Q_dec : ℝ) ^ 11)))
    (ht : t_min_dec ≤ t) :
    Window.RequiredAt (Q_dec ^ 12) J := by
  let K : w444176 d 2 := Levels.frame S J t Q_dec
  have hU : ValidBase K := p.validBase
  have hpos : K.w007501 := p.positiveDec
  have hneg : K.w291762 := p.negativeDec
  have hcoup : CoupledFrame K := p.coupledFrame
  have hH_sum : 3201 / t + 16 * (1 / (32 * (Q_dec : ℝ) ^ 11)) ≤ 1 / (Q_dec : ℝ) ^ 11 := by
    have h1 := t_H_dec p.ht.pos ht
    have h2 : 1 / (2 * (Q_dec : ℝ) ^ 11) + 16 * (1 / (32 * (Q_dec : ℝ) ^ 11)) =
        1 / (Q_dec : ℝ) ^ 11 := by ring
    linarith
  have hsup : SupplyDec K (K.w014017 * (130 / t ^ 3)) (1 / (Q_dec : ℝ) ^ 11) :=
    p.supplyDec le_rfl hH_sum
  have qp := queryParams_dec p ht
  have bnd := bounded_dec
  have I := Window.Broad.inputs
  have km := I.km
  have pm : (0 : ℝ) < Window.Broad.m := by exact_mod_cast (show 0 < Window.Broad.m by omega)
  have le_qtr := Window.quarter
  have big22 : 22 ≤ K.Q := le_trans (by decide) (Q_dec_bounds).1
  have hs : w554842 K Window.adjusted.dep Window.adjusted.τ :=
    ⟨bnd.wf.dep, bnd.tau, Window.graph.card22.trans big22, Window.graph.card22⟩
  have h16 : Fintype.card (w036615 Window.adjusted.dep) ≤ 16 := Window.graph.card.le
  have cnt : (Window.adjusted.rules.map (·.ω)).length ≤ K.Q := by
    rw [List.length_map]
    exact (show Window.adjusted.rules.length ≤ 22 from by
      rw [Window.graph.single]; decide).trans big22
  have small := Window.graph.admittedBal bnd Window.Broad.δ_upper Window.origin
    graph_P_tight graph_ω1
  have control := Precision.controlled Window.graph bnd
  have sum_le :
      ((Window.graph.listBal Window.Broad.s Window.initial).map w756867).sum ≤ K.Q ^ 2 :=
    (Window.graph.sizesBal Window.Broad.s Window.initial graph_P_supOnly).trans cap_le_Q_sq
  intro M hM hM'
  have sizeM : |(M : ℝ)| ≤ Real.exp ((Bridge.scale : ℝ) * K.J) := w403962.w188585 hM'
  obtain ⟨a, hqM, works⟩ := primeDec (k_sym := k_sym_dec) (k_sym_fine := k_sym_fine_dec)
    hU hsup hpos hs h16 tau_cub_window
    k_sym_hk1 k_sym_hk2 k_sym_hk3 k_sym_fine_hk2 k_sym_fine_hk3
    (Window.adjusted.rules.map (·.ω)) M Bridge.scale cnt hM scale_le_Q_sq sizeM
  refine ⟨a.q, a.q.property, hqM, (hU.w599225 a.q a.mem).2, fun y e_pow hV hgoal => ?_⟩
  have adm := w407216 (e := Window.e) hV
  obtain ⟨le_e, hadm_v, _, _⟩ := admissible_dec a (Q_dec ^ 12) y e_pow hU le_rfl adm
  obtain ⟨V⟩ := choose_dec a hU hs h16 hsup qp
  have ok : ∀ r ∈ Window.adjusted.rules, a.HasPoint r.ω := fun r hr =>
    works r.ω (List.mem_map.mpr ⟨r, hr, rfl⟩)
      (fun l => (adm.wt r hr l).imp_right And.left)
  obtain ⟨L, hL_eval⟩ := splitLattice_of_queries (s := Window.Broad.s.base)
    (k := Bridge.scale) (w_single := w_single_dec) (sqrt_ws := sqrt_ws_dec) (D := Q_dec ^ 12)
    V hU hneg hs h16 hcoup qp control le_rfl adm ok
  obtain ⟨P, hP, neq, avoids, X, uniform, close⟩ :=
    reduce_dec V hU hs qp
      ((Window.graph.listBal Window.Broad.s Window.initial).map (·.map (sendDec a y e_pow)))
      M Bridge.scale
      (send_valid_dec small hadm_v)
      (send_width_sq_dec sum_le) hM scale_le_Q_sq sizeM
  have : Fact (P : ℕ).Prime := ⟨P.property⟩
  have : NeZero (P : ℕ) := ⟨P.property.ne_zero⟩
  have : NeZero ((P : ℕ) ^ 2) := ⟨pow_ne_zero _ P.property.ne_zero⟩
  have unit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((Nat.coprime_primes a.q.property P.property).mpr
        (fun h => neq (Subtype.ext h.symm))).pow_right _)
  have floor : (Window.Broad.m : ℝ) ≤ K.w338779 := by
    have h' : 2 * (Window.Broad.m : ℝ) ≤ K.w014017 :=
      le_trans (by exact_mod_cast slack_dec) hU.w212723
    linarith only [h', hU.w797536.1, Nat.cast_nonneg (α := ℝ) Window.Broad.m]
  have bound : K.w338779 ^ 3 ≤ (P : ℕ) := by
    refine le_trans (pow_le_pow_left₀ hU.w604020.le ?_ 3) (hU.w599225 P hP).1
    linarith only [hU.w355061, hU.w797536.2]
  have pσ : 0 < K.w338779 := pm.trans_le floor
  have σ1 : 1 ≤ K.w338779 :=
    (show (1 : ℝ) ≤ Window.Broad.m from by exact_mod_cast (show 1 ≤ Window.Broad.m by omega)).trans
      floor
  have eq_σ : (1 - Window.e) * (Window.Broad.s.base.N * K.w338779) ≤ K.w338779 :=
    (mul_le_of_le_one_left (mul_nonneg Window.Broad.s.base.w161285.le pσ.le)
      (by linarith only [Window.e_pos])).trans
      (mul_le_of_le_one_left pσ.le Window.Broad.N_upper)
  have ex_ζ : w560388.v307400 (K.level.w530544 P) (K.w338779 ^ 2) := by
    rw [hU.w877700]; exact K.level.isExact P hP
  refine ⟨(P : ℕ), inferInstance, (1 - Window.e) * (Window.Broad.s.base.N * K.w338779),
    Arithmetic.not_dvd_mul neq avoids, ?_, ?_, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (show (Bridge.scale : ℝ) + 1 ≤ Window.Broad.m by exact_mod_cast km).trans
      (floor.trans ((le_self_pow₀ σ1 (by norm_num : (3 : ℕ) ≠ 0)).trans bound))
  · exact I.low.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left floor Window.Broad.s.base.w161285.le)
      (by linarith only [le_qtr]))
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith only [le_qtr])
      (mul_nonneg Window.Broad.s.base.w161285.le pσ.le)) eq_σ 3).trans bound
  have laws := I.law (P : ℕ) (A.res P) (K.level.w530544 P) K.w338779
    (w900112 a.q a.w734448 0 X) y' ex_ζ
    (w564372 a.w734448 0 X unit uniform) floor bound
  have fitMod : L.FitsMod (Window.graph.listBal Window.Broad.s Window.initial)
      (K.level.w530544 P) K.w338779 (w900112 a.q a.w734448 0 X)
      (Arithmetic.sites Window.adjusted (P : ℕ) y') (1299 * u0_dec) := by
    intro x hx
    have b1 := close _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [w935253, framed_eval_dec X unit le_e hy' x, ← hL_eval x] at b1
    exact b1
  have hws : 82 * (w756867 Window.graph.f.P + 3) ≤ w_single_dec := by
    rw [graph_P_count]; exact le_rfl
  have rules := Window.graph.transferSplit (s := Window.Broad.s) (η := eta_dec)
    (g_max := 1 / 296) (diff_max := 1 / 20000)
    bnd Window.Broad.δ_upper Window.origin hU.w705503
    graph_P_supOnly graph_P_tight graph_ω1
    (by have := u0_dec_pos; positivity)
    (by have := u0_dec_pos; positivity)
    (by have := u0_dec_pos; positivity)
    hws graph_fg_le (graph_diff_le hgoal) adm hy' L fitMod split_pay_dec
  refine ⟨_, laws, rate_dec (T := Window.table) Window.e_pos.le
    (by norm_num [Window.e]) I.nonneg window_pay_dec ?_ rules⟩
  exact laws.nonneg

theorem estimate_dec : Threshold.Estimate ((2 : ℝ) ^ 279926) := by
  refine Window.sharpAt ?_ charge_dec (by decide)
  intro J hj
  rw [Nat.cast_pow, Nat.cast_ofNat] at hj
  obtain ⟨t, sizes123, ht_min, hmarg, hhlvl⟩ := chooseHeight_dec hj
  have hprec := t_prec_dec ht_min
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  have hc2000 := w403962.w233010.w619976.w196616 d
  have hQ100 : 100 ≤ Q_dec := le_trans (by decide) (Q_dec_bounds).1
  obtain ⟨bounds, count⟩ := gridRondo123 sizes123 hQ100 hprec
  have hcyc1 : 1 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hj)
    linarith
  have ht1 : 1 ≤ t := sizes123.one
  have ht0 : 0 < t := sizes123.pos
  have hQ1 : (1 : ℝ) ≤ (Q_dec : ℝ) ^ 11 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ Q_dec from le_trans (by decide) hQ100))
  set Y_res : ℝ := 8 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 171
  set h_lvl : ℝ := 1 / (32 * (Q_dec : ℝ) ^ 11)
  have hlvl0 : 0 ≤ h_lvl := by dsimp only [h_lvl]; have := Q_dec_pos; positivity
  have hlvl1 : h_lvl ≤ 1 := by
    dsimp only [h_lvl]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hY0 : 0 ≤ Y_res := by
    dsimp only [Y_res]
    have : 0 ≤ 2 * Real.log J + 4 := by linarith
    positivity
  have hYJ : Y_res ≤ t ^ 51 * J := by
    have h120 : t ^ 120 ≤ (Q_dec : ℝ) ^ 11 * t ^ 122 :=
      (pow_le_pow_right₀ ht1 (by decide : 120 ≤ 122)).trans
        (le_mul_of_one_le_left (by positivity) hQ1)
    have h8 : 8 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 120 ≤ J := by
      refine le_trans ?_ hhlvl
      have hcyc_nn : 0 ≤ (2 * Real.log J + 4) ^ 60 :=
        pow_nonneg (zero_le_one.trans hcyc1) 60
      calc 8 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 120
          ≤ 544 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * ((Q_dec : ℝ) ^ 11 * t ^ 122) :=
            mul_le_mul (by nlinarith) h120 (by positivity) (by positivity)
        _ = 544 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * (Q_dec : ℝ) ^ 11 * t ^ 122 := by ring
    calc Y_res = t ^ 51 * (8 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 120) := by
          dsimp only [Y_res]; ring
      _ ≤ t ^ 51 * J := mul_le_mul_of_nonneg_left h8 (by positivity)
  have hY_lvl : 2 * t ^ 2 * (t ^ 51 * Y_res + 4000 * t ^ 112) ≤ h_lvl * (t ^ 102 * J) := by
    have h114 : 8000 * t ^ 114 ≤ 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 224 := by
      have hc60 : (1 : ℝ) ≤ (2 * Real.log J + 4) ^ 60 := one_le_pow₀ hcyc1
      calc 8000 * t ^ 114 ≤ (10 ^ 108 * (2 * Real.log J + 4) ^ 60) * t ^ 224 :=
            mul_le_mul (by linarith) (pow_le_pow_right₀ ht1 (by decide : 114 ≤ 224))
              (by positivity) (by positivity)
        _ = 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 224 := by ring
    have h17 : 2 * t ^ 2 * (t ^ 51 * Y_res + 4000 * t ^ 112) ≤
        17 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 224 := by
      have hexp : 2 * t ^ 2 * (t ^ 51 * Y_res + 4000 * t ^ 112) =
          16 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 224 + 8000 * t ^ 114 := by
        dsimp only [Y_res]; ring
      linarith
    dsimp only [h_lvl]
    rw [one_div_mul_eq_div, le_div_iff₀ (by have := Q_dec_pos; positivity)]
    calc (2 * t ^ 2 * (t ^ 51 * Y_res + 4000 * t ^ 112)) * (32 * (Q_dec : ℝ) ^ 11)
        ≤ (17 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * t ^ 224) * (32 * (Q_dec : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_right h17 (by have := Q_dec_pos; positivity)
      _ = t ^ 102 * (544 * 10 ^ 108 * (2 * Real.log J + 4) ^ 60 * (Q_dec : ℝ) ^ 11 * t ^ 122) := by
          ring
      _ ≤ t ^ 102 * J := mul_le_mul_of_nonneg_left hhlvl (by positivity)
  obtain ⟨S, hb, hsizes, _⟩ :=
    levelsRondo123 hc2000 sizes123 (Residue.rondo123 d hc2000 sizes123 hmarg)
      hlvl0 hY0 hYJ hY_lvl _ bounds count
  have hD : S.w199728 * 792 * 256 ≤ (S.lam : ℝ) / (Q_dec : ℝ) ^ 22 := by
    have bound : 1584 * 256 * (Q_dec : ℝ) ^ 22 ≤ t ^ 2 := by
      have h1024 : (1024 * (Q_dec : ℝ) ^ 11) ^ 3 ≤ t ^ 3 := by
        convert hprec using 1; ring
      have h1 : 1024 * (Q_dec : ℝ) ^ 11 ≤ t :=
        le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) ht0.le h1024
      calc 1584 * 256 * (Q_dec : ℝ) ^ 22 ≤ (1024 * (Q_dec : ℝ) ^ 11) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have cp := hb.w199728.2
    have two : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
      rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
    rw [two] at cp
    have qpos := Q_dec_pos
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cp (by norm_num : (0 : ℝ) ≤ 792))
      (by norm_num : (0 : ℝ) ≤ 256)).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_left bound S.lam.coe_nonneg)
  have p : ParamsDec S J t Q_dec h_lvl :=
    { num := hb
      hlvl := ⟨hlvl0, hlvl1⟩
      sizes := hsizes
      ht := sizes123
      hQ := le_trans (by decide) (Q_dec_bounds).1
      upper := (Q_dec_bounds).2.trans (Nat.pow_le_pow_right (by decide) (by decide))
      prec := hprec
      hD := hD }
  exact required_dec p ht_min

#print axioms estimate_dec

end WindowTransferDec
end ErdosWoods.Three.Decoupled
