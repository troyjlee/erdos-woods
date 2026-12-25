import Three.Decoupled.Queries
import Three.Window.Criterion
import Three.Cutoff.Solution

/-!
# Height criterion `H = 296524` from the decoupled frame and split-error lattice

Instantiates `ParamsDec`, `PrimeLiftDec`, `QueryParams`, `splitLattice_of_queries`, and
`Charts.Test.transferSplit` on `Window.graph` at the decoupled ramp scale
`Q_dec = (21673101 * 2^78)^2 ≈ 2^{204.74}` and fine Gaussian-coupling scale
`ε_step = 547589097634067238 / 2^4826 ≈ 2^{-4767.07}`, proving `Threshold.Estimate ((2 : ℝ) ^ 296524)`.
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

def z_dec : ℕ := 21673101 * 2 ^ 78
def Q_dec : ℕ := z_dec ^ 2
def k_sym_dec : ℕ := 3380
def w_single_dec : ℕ := 82 * (Bridge.nodeCount + 3)
def r_t_dec : ℕ := 2616245

def u0_dec : ℝ := 282843 / (100000 * (z_dec : ℝ) ^ 11)
def rad_dec : ℝ := 23120307 / (2 : ℝ) ^ 2293
def eps_dec : ℝ := 547589097634067238 / (2 : ℝ) ^ 4826
def C_gap_dec : ℝ := 82
def t_min_dec : ℝ := (r_t_dec : ℝ) * (2 : ℝ) ^ 2370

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

private theorem Q_dec_bounds : 2 ^ 204 ≤ Q_dec ∧ Q_dec ≤ 2 ^ 206 := by
  constructor
  · unfold Q_dec z_dec; decide +kernel
  · unfold Q_dec z_dec; decide +kernel

private theorem charge_dec : Q_dec ^ 12 ≤ Refine.smallCharge := by
  calc Q_dec ^ 12 ≤ (2 ^ 206) ^ 12 := Nat.pow_le_pow_left (Q_dec_bounds).2 12
    _ ≤ Refine.smallCharge := by unfold Refine.smallCharge; decide +kernel

private theorem scale_le_Q_sq : (Bridge.scale : ℝ) ≤ (Q_dec : ℝ) ^ 2 := by
  exact_mod_cast (show Bridge.scale ≤ Q_dec ^ 2 by unfold Q_dec z_dec; decide +kernel)

private theorem cap_le_Q_sq : Rule.capacity ≤ Q_dec ^ 2 := by
  have h1 : Rule.capacity ≤ 2 ^ 231 := le_of_lt Rule.capacity_small
  calc Rule.capacity ≤ 2 ^ 231 := h1
    _ ≤ (2 ^ 204) ^ 2 := by decide +kernel
    _ ≤ Q_dec ^ 2 := Nat.pow_le_pow_left (Q_dec_bounds).1 2

private theorem w_single_q9 : w_single_dec * 4 ≤ Q_dec ^ 9 := by
  have hw : w_single_dec ≤ Rule.capacity := by
    unfold w_single_dec Rule.capacity; omega
  have h1 : Rule.capacity ≤ 2 ^ 231 := le_of_lt Rule.capacity_small
  calc w_single_dec * 4 ≤ 2 ^ 231 * 4 := Nat.mul_le_mul_right 4 (hw.trans h1)
    _ ≤ (2 ^ 204) ^ 9 := by decide +kernel
    _ ≤ Q_dec ^ 9 := Nat.pow_le_pow_left (Q_dec_bounds).1 9

private theorem slack_dec : 2 * Window.Broad.m ≤ Q_dec ^ 60 := by
  have hm : Window.Broad.m ≤ 2 ^ 1920 := le_of_lt Window.Broad.m_upper
  calc 2 * Window.Broad.m ≤ 2 * 2 ^ 1920 := Nat.mul_le_mul_left 2 hm
    _ ≤ (2 ^ 204) ^ 60 := by decide +kernel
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
  calc 2 ^ (2 * k_sym_dec) * 2 ≤ (2 ^ 204) ^ 50 := by unfold k_sym_dec; decide +kernel
    _ ≤ Q_dec ^ 50 := Nat.pow_le_pow_left (Q_dec_bounds).1 50

private theorem k_sym_hk3 : 2 * k_sym_dec ≤ 10 * Q_dec := by
  calc 2 * k_sym_dec ≤ 10 * 2 ^ 204 := by unfold k_sym_dec; decide +kernel
    _ ≤ 10 * Q_dec := Nat.mul_le_mul_left 10 (Q_dec_bounds).1

private theorem hexp_gap_dec : Real.exp (-(C_gap_dec ^ 2 / 2)) ≤ eps_dec / 56 := by
  have he1 : (19 / 7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h3362 : (19 / 7 : ℝ) ^ 3362 ≤ Real.exp (C_gap_dec ^ 2 / 2) := by
    calc (19 / 7 : ℝ) ^ 3362 ≤ (Real.exp 1) ^ 3362 := pow_le_pow_left₀ (by norm_num) he1 3362
      _ = Real.exp (C_gap_dec ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]; unfold C_gap_dec; norm_num
  have hcert : 56 / eps_dec ≤ (19 / 7 : ℝ) ^ 3362 := by
    unfold eps_dec
    rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 56 * 2 ^ 4826 * 7 ^ 3362 ≤ 19 ^ 3362 * 547589097634067238 by
      decide +kernel)
  have hle : 56 / eps_dec ≤ Real.exp (C_gap_dec ^ 2 / 2) := hcert.trans h3362
  have h1 : 56 ≤ Real.exp (C_gap_dec ^ 2 / 2) * eps_dec := (div_le_iff₀ eps_dec_pos).1 hle
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_mul_eq_mul_div, one_le_div (by norm_num : (0 : ℝ) < 56)]
  linarith

private theorem hrow_rad_dec :
    (w_single_dec : ℝ) * (eps_dec + 1 / (Q_dec : ℝ) ^ 60) ≤ rad_dec ^ 2 := by
  have hq60 : 1 / (Q_dec : ℝ) ^ 60 ≤ 1 / (2 : ℝ) ^ 4826 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hQ : (2 : ℝ) ^ 204 ≤ Q_dec := by exact_mod_cast (Q_dec_bounds).1
    calc (2 : ℝ) ^ 4826 ≤ ((2 : ℝ) ^ 204) ^ 60 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      _ ≤ (Q_dec : ℝ) ^ 60 := pow_le_pow_left₀ (by norm_num) hQ 60
  calc (w_single_dec : ℝ) * (eps_dec + 1 / (Q_dec : ℝ) ^ 60)
      ≤ (w_single_dec : ℝ) * (eps_dec + 1 / (2 : ℝ) ^ 4826) :=
        mul_le_mul_of_nonneg_left (by linarith only [hq60]) (Nat.cast_nonneg _)
    _ ≤ rad_dec ^ 2 := by
        unfold eps_dec rad_dec
        rw [show (w_single_dec : ℝ) *
            (547589097634067238 / (2 : ℝ) ^ 4826 + 1 / (2 : ℝ) ^ 4826) =
            ((w_single_dec : ℝ) * 547589097634067239) / (2 : ℝ) ^ 4826 by ring]
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : w_single_dec * 547589097634067239 ≤ 23120307 ^ 2 * 2 ^ 240 := by
          unfold w_single_dec; decide +kernel
        have hc' : (w_single_dec : ℝ) * 547589097634067239 ≤
            (23120307 : ℝ) ^ 2 * (2 : ℝ) ^ 240 := by exact_mod_cast hc
        calc ((w_single_dec : ℝ) * 547589097634067239) * ((2 : ℝ) ^ 2293) ^ 2
            ≤ ((23120307 : ℝ) ^ 2 * (2 : ℝ) ^ 240) * ((2 : ℝ) ^ 2293) ^ 2 :=
              mul_le_mul_of_nonneg_right hc' (by positivity)
          _ = 23120307 ^ 2 * (2 : ℝ) ^ 4826 := by ring

private theorem hlow_step_dec :
    15 * Real.sqrt eps_dec * ((Q_dec : ℝ) ^ 5 * Real.sqrt Q_dec) ≤ 1 / 2000 * u0_dec := by
  rw [sqrt_Q_dec]
  have hQ : (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 := by
    unfold Q_dec; push_cast; ring
  rw [hQ]
  have hz := z_dec_pos
  refine (sq_le_sq₀ (by positivity) (by have := u0_dec_pos; positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt eps_dec_pos.le]
  unfold eps_dec u0_dec
  rw [show (1 / 2000 * (282843 / (100000 * (z_dec : ℝ) ^ 11))) ^ 2 =
    (282843 : ℝ) ^ 2 / (200000000 ^ 2 * (z_dec : ℝ) ^ 22) by ring]
  rw [show (15 : ℝ) ^ 2 * (547589097634067238 / (2 : ℝ) ^ 4826) * ((z_dec : ℝ) ^ 11) ^ 2 =
    (225 * 547589097634067238 * (z_dec : ℝ) ^ 22) / (2 : ℝ) ^ 4826 by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : 225 * 547589097634067238 * z_dec ^ 44 * 200000000 ^ 2 ≤ 282843 ^ 2 * 2 ^ 4826 := by
    unfold z_dec
    rw [mul_pow, ← pow_mul]
    have hsmall : 225 * 547589097634067238 * 21673101 ^ 44 * 200000000 ^ 2 ≤
        282843 ^ 2 * 2 ^ (4826 - 78 * 44) := by decide +kernel
    calc 225 * 547589097634067238 * (21673101 ^ 44 * 2 ^ (78 * 44)) * 200000000 ^ 2
        = (225 * 547589097634067238 * 21673101 ^ 44 * 200000000 ^ 2) * 2 ^ 3432 := by ring
      _ ≤ (282843 ^ 2 * 2 ^ (4826 - 78 * 44)) * 2 ^ 3432 := Nat.mul_le_mul_right _ hsmall
      _ = 282843 ^ 2 * 2 ^ 4826 := by rw [mul_assoc, ← pow_add]
  have hc' : (225 : ℝ) * 547589097634067238 * (z_dec : ℝ) ^ 44 * 200000000 ^ 2 ≤
      282843 ^ 2 * (2 : ℝ) ^ 4826 := by exact_mod_cast hc
  linarith [show (225 : ℝ) * 547589097634067238 * (z_dec : ℝ) ^ 22 *
      (200000000 ^ 2 * (z_dec : ℝ) ^ 22) =
      225 * 547589097634067238 * (z_dec : ℝ) ^ 44 * 200000000 ^ 2 by ring]

private theorem hup_rad_dec {A : v746865} {d : v622112 A} {K : w444176 d 2}
    (h : ValidBase K) (hQ : K.Q = Q_dec) :
    normRateDec K.Q k_sym_dec * K.w014017 * rad_dec ≤
      499 / 1000 * u0_dec * K.w338779 := by
  have hL_sq : K.w014017 ^ 2 ≤ ((1732051 / 1000000 : ℝ) * K.w338779) ^ 2 := by
    have hL3 : K.w014017 ^ 2 ≤ 3 * K.w338779 ^ 2 := by
      rw [h.w877700]; linarith [h.w001460.1, h.w001460.2.1]
    nlinarith [sq_nonneg K.w338779]
  have hLσ : K.w014017 ≤ (1732051 / 1000000 : ℝ) * K.w338779 :=
    (sq_le_sq₀ h.w355061.le (by have := h.w604020; positivity)).1 hL_sq
  rw [hQ]
  have hnr : normRateDec Q_dec k_sym_dec = 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 := by
    unfold normRateDec
    rw [sqrt_Q_dec, show (Q_dec : ℝ) ^ 5 * (z_dec : ℝ) = (z_dec : ℝ) ^ 11 by
      unfold Q_dec; push_cast; ring]
  rw [hnr]
  have hc : 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * (1732051 / 1000000) * rad_dec ≤
      499 / 1000 * u0_dec := by
    unfold rad_dec u0_dec k_sym_dec
    have hz := z_dec_pos
    rw [show (21 : ℝ) * ((3380 : ℕ) : ℝ) * (z_dec : ℝ) ^ 11 * (1732051 / 1000000) *
        (23120307 / (2 : ℝ) ^ 2293) =
        (21 * 3380 * 1732051 * 23120307 * (z_dec : ℝ) ^ 11) /
          (1000000 * (2 : ℝ) ^ 2293) by push_cast; ring]
    rw [show (499 / 1000 : ℝ) * (282843 / (100000 * (z_dec : ℝ) ^ 11)) =
        (499 * 282843) / (100000000 * (z_dec : ℝ) ^ 11) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 21 * 3380 * 1732051 * 23120307 * 100000000 * z_dec ^ 22 ≤
        499 * 282843 * 1000000 * 2 ^ 2293 := by
      unfold z_dec
      rw [mul_pow, ← pow_mul]
      have hs : 21 * 3380 * 1732051 * 23120307 * 100000000 * 21673101 ^ 22 ≤
          499 * 282843 * 1000000 * 2 ^ (2293 - 78 * 22) := by decide +kernel
      calc 21 * 3380 * 1732051 * 23120307 * 100000000 * (21673101 ^ 22 * 2 ^ (78 * 22))
          = (21 * 3380 * 1732051 * 23120307 * 100000000 * 21673101 ^ 22) * 2 ^ 1716 := by ring
        _ ≤ (499 * 282843 * 1000000 * 2 ^ (2293 - 78 * 22)) * 2 ^ 1716 :=
            Nat.mul_le_mul_right _ hs
        _ = 499 * 282843 * 1000000 * 2 ^ 2293 := by rw [mul_assoc, ← pow_add]
    have hn' : (21 : ℝ) * 3380 * 1732051 * 23120307 * 100000000 * (z_dec : ℝ) ^ 22 ≤
        499 * 282843 * 1000000 * (2 : ℝ) ^ 2293 := by exact_mod_cast hn
    linarith [show (21 * 3380 * 1732051 * 23120307 * (z_dec : ℝ) ^ 11) *
        (100000000 * (z_dec : ℝ) ^ 11) =
        21 * 3380 * 1732051 * 23120307 * 100000000 * (z_dec : ℝ) ^ 22 by ring]
  calc 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * K.w014017 * rad_dec
      ≤ 21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * ((1732051 / 1000000) * K.w338779) * rad_dec := by
        have := z_dec_pos; have := rad_dec_pos; unfold k_sym_dec; gcongr
    _ = (21 * (k_sym_dec : ℝ) * (z_dec : ℝ) ^ 11 * (1732051 / 1000000) * rad_dec) * K.w338779 := by
        ring
    _ ≤ (499 / 1000 * u0_dec) * K.w338779 := mul_le_mul_of_nonneg_right hc h.w604020.le
    _ = 499 / 1000 * u0_dec * K.w338779 := by ring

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

private theorem chooseHeight_dec {J : ℝ} (hi : (2 : ℝ) ^ 296524 ≤ J) :
    ∃ t : ℝ, Residue.SizesAt 124 J t ∧ t_min_dec ≤ t := by
  have pj : 0 < J := lt_of_lt_of_le (by positivity) hi
  let t := Real.exp (Real.log J / 124)
  have ht : 0 < t := Real.exp_pos _
  have hj : t ^ 124 = J := by
    dsimp [t]
    rw [← Real.exp_nat_mul, show (↑(124 : ℕ) : ℝ) * (Real.log J / 124) = Real.log J by ring,
      Real.exp_log pj]
  have ht_min : t_min_dec ≤ t := by
    refine le_of_pow_le_pow_left₀ (by decide : (124 : ℕ) ≠ 0) ht.le ?_
    have hcert : t_min_dec ^ 124 ≤ (2 : ℝ) ^ 296524 := by
      unfold t_min_dec r_t_dec
      rw [mul_pow, ← pow_mul, show 2370 * 124 = (293880 : ℕ) by decide,
        show (296524 : ℕ) = 2644 + 293880 by decide, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (show 2616245 ^ 124 ≤ 2 ^ 2644 by decide +kernel)
    exact hcert.trans (hi.trans_eq hj.symm)
  have ht_pow : (2 : ℝ) ^ 2391 ≤ t := by
    refine le_trans ?_ ht_min
    unfold t_min_dec r_t_dec
    rw [show (2391 : ℕ) = 21 + 2370 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hl : 1280 ≤ Real.log t := by
    have h1 := Real.log_le_log (by positivity) ht_pow
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith
  have hlog : Real.log J = 124 * Real.log t := by rw [← hj, Real.log_pow]; push_cast; ring
  have p1 : 1 ≤ 2 * Real.log J + 4 := by linarith
  have p250 : 2 * Real.log J + 4 ≤ 250 * Real.log t := by linarith
  have hwin := window_bound_dec ht hl (zero_le_one.trans p1) p250
  refine ⟨t, ⟨ht, by linarith, hj.le, hwin, Real.le_sqrt_of_sq_le (le_trans ?_ hwin)⟩, ht_min⟩
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ p1 (by decide)) (by positivity) (by positivity)

private theorem t_prec_dec {t : ℝ} (ht : t_min_dec ≤ t) :
    1073741824 * (Q_dec : ℝ) ^ 33 ≤ t ^ 3 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 3)
  have hnat : 1073741824 * Q_dec ^ 33 ≤ (r_t_dec * 2 ^ 2370) ^ 3 := by
    have hQ : Q_dec ≤ 2 ^ 206 := (Q_dec_bounds).2
    calc 1073741824 * Q_dec ^ 33 ≤ 1073741824 * (2 ^ 206) ^ 33 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ 33)
      _ ≤ (r_t_dec * 2 ^ 2370) ^ 3 := by unfold r_t_dec; decide +kernel
  have hreal : (1073741824 : ℝ) * (Q_dec : ℝ) ^ 33 ≤ ((r_t_dec : ℝ) * (2 : ℝ) ^ 2370) ^ 3 := by
    exact_mod_cast hnat
  simpa only [t_min_dec] using hreal

private theorem t_H_dec {t : ℝ} (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    6433 / t ≤ 16 / (Q_dec : ℝ) ^ 11 := by
  have hQ := Q_dec_pos
  rw [div_le_div_iff₀ ht0 (pow_pos hQ 11)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 16))
  have hnat : 6433 * Q_dec ^ 11 ≤ 16 * (r_t_dec * 2 ^ 2370) := by
    have hQ206 : Q_dec ≤ 2 ^ 206 := (Q_dec_bounds).2
    calc 6433 * Q_dec ^ 11 ≤ 6433 * (2 ^ 206) ^ 11 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ206 11)
      _ ≤ 16 * (r_t_dec * 2 ^ 2370) := by unfold r_t_dec; decide +kernel
  have hreal : (6433 : ℝ) * (Q_dec : ℝ) ^ 11 ≤ 16 * ((r_t_dec : ℝ) * (2 : ℝ) ^ 2370) := by
    exact_mod_cast hnat
  simpa only [t_min_dec] using hreal

private theorem t_small_gap_dec {A : v746865} {d : v622112 A} {S : w361980 d 2} {J t : ℝ}
    (hb : Levels.Budget S 51 J t) (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    C_gap_dec * (32 * S.w199728) ≤ 13 / 120 * (S.lam : ℝ) * eps_dec := by
  have h199 := hb.w199728.2
  have htwo : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
  rw [htwo] at h199
  have ht2 : (64 * 120 * 82 : ℝ) / (13 * eps_dec) ≤ t ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 2)
    unfold eps_dec
    rw [show (13 : ℝ) * (547589097634067238 / (2 : ℝ) ^ 4826) =
      (13 * 547589097634067238) / (2 : ℝ) ^ 4826 by ring]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hnat : 64 * 120 * 82 * 2 ^ 4826 ≤
        (r_t_dec * 2 ^ 2370) ^ 2 * (13 * 547589097634067238) := by
      unfold r_t_dec
      rw [mul_pow, ← pow_mul]
      have hs : 64 * 120 * 82 * 2 ^ 86 ≤ 2616245 ^ 2 * (13 * 547589097634067238) := by
        decide +kernel
      calc 64 * 120 * 82 * 2 ^ 4826 = (64 * 120 * 82 * 2 ^ 86) * 2 ^ 4740 := by ring
        _ ≤ (2616245 ^ 2 * (13 * 547589097634067238)) * 2 ^ 4740 :=
            Nat.mul_le_mul_right _ hs
        _ = 2616245 ^ 2 * 2 ^ (2370 * 2) * (13 * 547589097634067238) := by ring
    have hreal : (64 * 120 * 82 : ℝ) * (2 : ℝ) ^ 4826 ≤
        ((r_t_dec : ℝ) * (2 : ℝ) ^ 2370) ^ 2 * (13 * 547589097634067238) := by
      exact_mod_cast hnat
    simpa only [t_min_dec] using hreal
  have hfrac : 64 * C_gap_dec / t ^ 2 ≤ 13 / 120 * eps_dec := by
    rw [div_le_iff₀ (pow_pos ht0 2)]
    rw [div_le_iff₀ (mul_pos (by norm_num) eps_dec_pos)] at ht2
    unfold C_gap_dec
    linarith
  calc C_gap_dec * (32 * S.w199728)
      ≤ C_gap_dec * (32 * (2 * (S.lam : ℝ) / t ^ 2)) := by
        unfold C_gap_dec; gcongr
    _ = (64 * C_gap_dec / t ^ 2) * (S.lam : ℝ) := by ring
    _ ≤ (13 / 120 * eps_dec) * (S.lam : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac S.lam.coe_nonneg
    _ = 13 / 120 * (S.lam : ℝ) * eps_dec := by ring

private theorem t_err_gap_dec {L t : ℝ} (hL : 0 < L) (ht0 : 0 < t) (ht : t_min_dec ≤ t) :
    2 * ((L * (130 / t ^ 3)) / (13 / 120 * L * eps_dec)) ^ 2 ≤ eps_dec / 28 := by
  have heq : (L * (130 / t ^ 3)) / (13 / 120 * L * eps_dec) =
      1200 / (t ^ 3 * eps_dec) := by
    have := hL.ne'; have := ht0.ne'; have := eps_dec_pos.ne'
    field_simp; ring
  rw [heq, div_pow, mul_div_assoc',
    div_le_div_iff₀ (by have := eps_dec_pos; positivity) (by norm_num)]
  have ht6 : (2 * 1200 ^ 2 * 28 : ℝ) ≤ (t ^ 3 * eps_dec) ^ 2 * eps_dec := by
    have ht_pow : t_min_dec ^ 6 ≤ t ^ 6 :=
      pow_le_pow_left₀ (by unfold t_min_dec r_t_dec; positivity) ht 6
    calc (2 * 1200 ^ 2 * 28 : ℝ)
        ≤ t_min_dec ^ 6 * eps_dec ^ 3 := by
          unfold eps_dec
          rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
          have hnat : 2 * 1200 ^ 2 * 28 * (2 ^ 4826) ^ 3 ≤
              (r_t_dec * 2 ^ 2370) ^ 6 * 547589097634067238 ^ 3 := by
            unfold r_t_dec
            rw [mul_pow, ← pow_mul, ← pow_mul]
            have hs : 2 * 1200 ^ 2 * 28 * 2 ^ 258 ≤
                2616245 ^ 6 * 547589097634067238 ^ 3 := by decide +kernel
            calc 2 * 1200 ^ 2 * 28 * 2 ^ (4826 * 3)
                = (2 * 1200 ^ 2 * 28 * 2 ^ 258) * 2 ^ 14220 := by ring
              _ ≤ (2616245 ^ 6 * 547589097634067238 ^ 3) * 2 ^ 14220 :=
                  Nat.mul_le_mul_right _ hs
              _ = 2616245 ^ 6 * 2 ^ (2370 * 6) * 547589097634067238 ^ 3 := by ring
          have hreal : (2 * 1200 ^ 2 * 28 : ℝ) * ((2 : ℝ) ^ 4826) ^ 3 ≤
              ((r_t_dec : ℝ) * (2 : ℝ) ^ 2370) ^ 6 * 547589097634067238 ^ 3 := by
            exact_mod_cast hnat
          simpa only [t_min_dec] using hreal
      _ ≤ t ^ 6 * eps_dec ^ 3 :=
          mul_le_mul_of_nonneg_right ht_pow (pow_nonneg eps_dec_pos.le 3)
      _ = (t ^ 3 * eps_dec) ^ 2 * eps_dec := by ring
  linarith

private theorem queryParams_dec {A : v746865} {d : v622112 A} {S : w361980 d 2} {J t : ℝ}
    (hb : Levels.Budget S 51 J t)
    (p : ParamsDec S J t Q_dec (1 / t))
    (ht : t_min_dec ≤ t) :
    QueryParams (Levels.frame S J t Q_dec) k_sym_dec w_single_dec u0_dec
      ((Levels.frame S J t Q_dec).w014017 * (130 / t ^ 3)) (6433 / t)
      rad_dec eps_dec C_gap_dec := by
  let K := Levels.frame S J t Q_dec
  have hU : ValidBase K := p.validBase
  have hz := z_dec_pos
  have hQ := Q_dec_pos
  have ht0 := p.ht.pos
  have hQ_eq : K.Q = Q_dec := rfl
  refine
    { hu0_pos := u0_dec_pos
      hu0_le := by
        unfold u0_dec
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 282843 * 1000 ≤ 100000 * z_dec ^ 11 := by unfold z_dec; decide +kernel
        exact_mod_cast this
      hu0_sigma := by
        have hq60 : (Q_dec : ℝ) ^ 60 ≤ K.w014017 := hU.w212723
        have hσ : (Q_dec : ℝ) ^ 60 / 2 ≤ K.w338779 := by
          linarith [hq60, hU.w797536.1, hU.w355061]
        calc (4000 : ℝ) ≤ u0_dec * ((Q_dec : ℝ) ^ 60 / 2) := by
              unfold u0_dec Q_dec
              push_cast
              rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
              have : 4000 * (100000 * z_dec ^ 11 * 2) ≤ 282843 * (z_dec ^ 2) ^ 60 := by
                have hz1 : 4000 * 200000 ≤ 282843 * z_dec := by unfold z_dec; decide +kernel
                have hz2 : z_dec ^ 12 ≤ z_dec ^ 120 :=
                  Nat.pow_le_pow_right (by unfold z_dec; decide) (by decide)
                calc 4000 * (100000 * z_dec ^ 11 * 2)
                    = (4000 * 200000) * z_dec ^ 11 := by ring
                  _ ≤ (282843 * z_dec) * z_dec ^ 11 := Nat.mul_le_mul_right _ hz1
                  _ = 282843 * z_dec ^ 12 := by ring
                  _ ≤ 282843 * z_dec ^ 120 := Nat.mul_le_mul_left _ hz2
                  _ = 282843 * (z_dec ^ 2) ^ 60 := by rw [← pow_mul]
              exact_mod_cast this
          _ ≤ u0_dec * K.w338779 := mul_le_mul_of_nonneg_left hσ u0_dec_pos.le
      hH_le := t_H_dec ht0 ht
      hS_u0 := by
        rw [hQ_eq]
        unfold u0_dec Q_dec
        push_cast
        rw [div_pow, show ((z_dec : ℝ) ^ 2) ^ 11 = ((z_dec : ℝ) ^ 11) ^ 2 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 8 * (100000 : ℝ) ^ 2 ≤ 282843 ^ 2 := by norm_num
        nlinarith [sq_nonneg ((z_dec : ℝ) ^ 11)]
      hk3 := k_sym_hk3
      hw_q9 := w_single_q9
      hrad_pos := rad_dec_pos
      hC := by unfold C_gap_dec; norm_num
      hε_pos := eps_dec_pos
      hq60_ε := by
        rw [hQ_eq]; unfold eps_dec
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (2 : ℝ) ^ 204 ≤ Q_dec := by exact_mod_cast (Q_dec_bounds).1
        calc 1 * (2 : ℝ) ^ 4826 ≤ 547589097634067238 * ((2 : ℝ) ^ 204) ^ 60 := by
              rw [one_mul, ← pow_mul]
              exact le_trans (pow_le_pow_right₀ (by norm_num) (by decide : 4826 ≤ 204 * 60))
                (le_mul_of_one_le_left (by positivity) (by norm_num))
          _ ≤ 547589097634067238 * (Q_dec : ℝ) ^ 60 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 60) (by norm_num)
      hq22_u0 := by
        rw [hQ_eq]; unfold u0_dec Q_dec
        push_cast
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 * (1000 * (100000 * z_dec ^ 11)) ≤ 282843 * (z_dec ^ 2) ^ 22 := by
          have h1 : 100000000 ≤ 282843 * z_dec := by unfold z_dec; decide +kernel
          have h2 : z_dec ^ 12 ≤ z_dec ^ 44 :=
            Nat.pow_le_pow_right (by unfold z_dec; decide) (by decide)
          calc 1 * (1000 * (100000 * z_dec ^ 11)) = 100000000 * z_dec ^ 11 := by ring
            _ ≤ (282843 * z_dec) * z_dec ^ 11 := Nat.mul_le_mul_right _ h1
            _ = 282843 * z_dec ^ 12 := by ring
            _ ≤ 282843 * z_dec ^ 44 := Nat.mul_le_mul_left _ h2
            _ = 282843 * (z_dec ^ 2) ^ 22 := by rw [← pow_mul]
        exact_mod_cast this
      hq10_u0 := by
        rw [hQ_eq]; unfold u0_dec Q_dec
        push_cast
        rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 60 * (2000 * (100000 * z_dec ^ 11)) ≤ 282843 * (z_dec ^ 2) ^ 10 := by
          have h1 : 12000000000 ≤ 282843 * z_dec ^ 9 := by unfold z_dec; decide +kernel
          calc 60 * (2000 * (100000 * z_dec ^ 11)) = 12000000000 * z_dec ^ 11 := by ring
            _ ≤ (282843 * z_dec ^ 9) * z_dec ^ 11 := Nat.mul_le_mul_right _ h1
            _ = 282843 * (z_dec ^ 2) ^ 10 := by ring
        exact_mod_cast this
      hsmall_gap := by
        change C_gap_dec * (32 * S.w199728) ≤ 13 / 120 * (S.lam : ℝ) * eps_dec
        exact t_small_gap_dec hb ht0 ht
      hexp_gap := hexp_gap_dec
      herr_gap := t_err_gap_dec hU.w355061 ht0 ht
      hrow_rad := hrow_rad_dec
      hup_rad := hup_rad_dec hU rfl
      hlow_step := hlow_step_dec }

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

private theorem send_valid_dec {T : w673368} {k k_sym : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K T.dep T.τ k_sym}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    {xs : List (Arithmetic.Query T)}
    (small : ∀ x ∈ xs, x.v783589 (Arithmetic.Allowed T k))
    (adm : ∀ v, a.v732368 (w374670 a.q a.w734448 y e v)) :
    ∀ x ∈ xs.map (·.map (sendDec a y e)), x.v783589 a.w736792 := by
  intro x h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  exact w689164.v783589.v011456 (q := fun i => a.w736792 (sendDec a y e i))
    (q' := a.w736792) (g := fun i => .atom (sendDec a y e i))
    (fun _ h => h) ((small z hz).mono (fun i hi => ⟨adm i.y.1, hi.1, hi.2.1⟩))

private theorem send_width_sq_dec {T : w673368} {k_sym : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K T.dep T.τ k_sym}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    {xs : List (Arithmetic.Query T)}
    (le : (xs.map w756867).sum ≤ K.Q ^ 2) :
    ((xs.map (·.map (sendDec a y e))).map w756867).sum ≤ K.Q ^ 2 := by
  simpa only [List.map_map, Function.comp_def, w935253] using le

private theorem framed_eval_dec {k_sym : ℕ}
    {A : v746865} {d : v622112 A} {K : w444176 d 2}
    {a : PrimeLiftDec K Window.adjusted.dep Window.adjusted.τ k_sym}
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

private def c_eta_num : ℕ :=
  1303109088829222455985418667589186478483914431258532960909919212506053219809

private def eta_dec : ℝ := ((c_eta_num : ℝ) / 59000) * u0_dec

private theorem graph_P_count : w756867 Window.graph.f.P = Bridge.nodeCount := by
  change w756867 (Window.combined.map (w300223 Window.e)) = Bridge.nodeCount
  rw [w935253, Window.combined_count]

private theorem graph_fg_le : Window.graph.f.g ≤ 1 / 295 := by
  change (1 - Window.e) * Window.price ≤ 1 / 295
  norm_num [Window.e, Window.price]

private theorem graph_rγ_le : Window.graph.r.γ ≤ 1 / 295 := by
  change (1 - Window.e) * Window.gamma + Window.e ≤ 1 / 295
  norm_num [Window.e, Window.gamma]

private theorem split_pay_dec :
    (((82 * (2 * w756867 Window.graph.f.P + 4) + 115 : ℕ) : ℝ) *
        (1 / 2 * u0_dec + 1 / 4 * u0_dec + 1 / 1000 * u0_dec) +
        2500 * u0_dec + 500 * u0_dec) / Window.Broad.s.base.N +
      (1 / 295 : ℝ) * (((82 * (2 * w756867 Window.graph.f.P + 9) : ℕ) : ℝ) *
        (338 * u0_dec)) ≤ eta_dec := by
  rw [graph_P_count, Window.Broad.width]
  unfold eta_dec
  have heq : (((82 * (2 * Bridge.nodeCount + 4) + 115 : ℕ) : ℝ) * (751 / 1000) + 3000) / (1 / 7) +
      (1 / 295 : ℝ) * (((82 * (2 * Bridge.nodeCount + 9) : ℕ) : ℝ) * 338) ≤
      (c_eta_num : ℝ) / 59000 := by
    rw [show (((82 * (2 * Bridge.nodeCount + 4) + 115 : ℕ) : ℝ) * (751 / 1000) + 3000) / (1 / 7) =
        7 * (((82 * (2 * Bridge.nodeCount + 4) + 115 : ℕ) : ℝ) * (751 / 1000) + 3000) by ring,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 59000)]
    have hnat : 7 * ((82 * (2 * Bridge.nodeCount + 4) + 115) * 751 + 3000 * 1000) * 59 +
        82 * (2 * Bridge.nodeCount + 9) * 338 * 200 ≤ c_eta_num := by
      unfold c_eta_num; decide +kernel
    have hreal : (7 : ℝ) * (((82 * (2 * Bridge.nodeCount + 4) + 115 : ℕ) : ℝ) * 751 + 3000000) *
        59 + ((82 * (2 * Bridge.nodeCount + 9) : ℕ) : ℝ) * 338 * 200 ≤ c_eta_num := by
      exact_mod_cast hnat
    linarith
  have hmul := mul_le_mul_of_nonneg_right heq u0_dec_pos.le
  linarith

private theorem window_pay_dec :
    Window.Broad.F * eta_dec ≤ (1 - Window.e) * (Window.e / 5) := by
  unfold Window.Broad.F eta_dec u0_dec Window.e
  have hz := z_dec_pos
  rw [show ((Volume.factor 60 Window.Broad.D : ℕ) : ℝ) *
      (((c_eta_num : ℝ) / 59000) * (282843 / (100000 * (z_dec : ℝ) ^ 11))) =
      (((Volume.factor 60 Window.Broad.D : ℕ) : ℝ) * c_eta_num * 282843) /
        (5900000000 * (z_dec : ℝ) ^ 11) by ring]
  rw [show (1 - (1 / 205700 : ℝ)) * ((1 / 205700 : ℝ) / 5) =
      (205699 : ℝ) / (5 * 205700 ^ 2) by norm_num]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show Volume.factor 60 Window.Broad.D * c_eta_num * 282843 *
      (5 * 205700 ^ 2) ≤ 205699 * (5900000000 * z_dec ^ 11) by
    unfold Volume.factor Window.Broad.D c_eta_num z_dec; decide +kernel)

private theorem bounded_dec :
    Arithmetic.Bounded Window.adjusted Window.Broad.s.base Bridge.scale :=
  Window.size le_rfl Window.Broad.A_upper Window.Broad.ε_upper
    Window.Broad.N_upper Window.Broad.N_lower

private theorem required_dec {A : v746865} {d : v622112 A} {S : w361980 d 2} {J t : ℝ}
    (hb : Levels.Budget S 51 J t)
    (p : ParamsDec S J t Q_dec (1 / t))
    (ht : t_min_dec ≤ t) :
    Window.Required (Q_dec ^ 12) J := by
  let K : w444176 d 2 := Levels.frame S J t Q_dec
  have hU : ValidBase K := p.validBase
  have hpos : K.w007501 := p.positiveDec
  have hneg : K.w291762 := p.negativeDec
  have hcoup : CoupledFrame K := p.coupledFrame
  have hsup : SupplyDec K (K.w014017 * (130 / t ^ 3)) (6433 / t) :=
    p.supplyDec le_rfl (le_of_eq (by ring))
  have qp := queryParams_dec hb p ht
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
  have small := Window.graph.admitted bnd Window.Broad.δ_upper Window.origin
  have control := Precision.controlled Window.graph bnd
  have sum_le : ((Window.graph.list Window.Broad.s Window.initial).map w756867).sum ≤ K.Q ^ 2 :=
    (Window.graph.sizes Window.Broad.s Window.initial bnd.wf).trans cap_le_Q_sq
  intro M hM hM'
  have sizeM : |(M : ℝ)| ≤ Real.exp ((Bridge.scale : ℝ) * K.J) := w403962.w188585 hM'
  obtain ⟨a, hqM, works⟩ := primeDec (k_sym := k_sym_dec) hU hsup hpos hs h16
    (by decide : 1 ≤ k_sym_dec) k_sym_hk1 k_sym_hk2 k_sym_hk3
    (Window.adjusted.rules.map (·.ω)) M Bridge.scale cnt hM scale_le_Q_sq sizeM
  refine ⟨a.q, a.q.property, hqM, (hU.w599225 a.q a.mem).2, fun y e_pow hV => ?_⟩
  have adm := w407216 (e := Window.e) hV
  obtain ⟨le_e, hadm_v, _, _⟩ := admissible_dec a (Q_dec ^ 12) y e_pow hU le_rfl adm
  obtain ⟨V⟩ := choose_dec a hU hs h16 hsup qp
  have ok : ∀ r ∈ Window.adjusted.rules, a.HasPoint r.ω := fun r hr =>
    works r.ω (List.mem_map.mpr ⟨r, hr, rfl⟩)
      (fun l => (adm.wt r hr l).imp_right And.left)
  obtain ⟨L, hL_eval⟩ := splitLattice_of_queries (s := Window.Broad.s.base)
    (k := Bridge.scale) (w_single := w_single_dec) (D := Q_dec ^ 12)
    V hU hneg hs h16 hcoup qp control le_rfl adm ok
  obtain ⟨P, hP, neq, avoids, X, uniform, close⟩ :=
    reduce_dec V hU hs qp
      ((Window.graph.list Window.Broad.s Window.initial).map (·.map (sendDec a y e_pow)))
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
  have fitMod : L.FitsMod (Window.graph.list Window.Broad.s Window.initial)
      (K.level.w530544 P) K.w338779 (w900112 a.q a.w734448 0 X)
      (Arithmetic.sites Window.adjusted (P : ℕ) y') (338 * u0_dec) := by
    intro x hx
    have b1 := close _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [w935253, framed_eval_dec X unit le_e hy' x, ← hL_eval x] at b1
    exact b1
  have hws : 82 * (w756867 Window.graph.f.P + 3) ≤ w_single_dec := by
    rw [graph_P_count]; exact le_rfl
  have rules := Window.graph.transferSplit (s := Window.Broad.s) (η := eta_dec)
    (g_max := 1 / 295) bnd Window.Broad.δ_upper Window.origin hU.w705503
    (by have := u0_dec_pos; positivity) (by have := u0_dec_pos; positivity)
    hws graph_fg_le graph_rγ_le adm hy' L fitMod split_pay_dec
  refine ⟨_, laws, rate_dec (T := Window.table) Window.e_pos.le
    (by norm_num [Window.e]) I.nonneg window_pay_dec ?_ rules⟩
  exact laws.nonneg

theorem estimate_dec : Threshold.Estimate ((2 : ℝ) ^ 296524) := by
  refine Window.sharp ?_ charge_dec (by decide)
  intro J hj
  rw [Nat.cast_pow, Nat.cast_ofNat] at hj
  obtain ⟨t, sizes124, ht_min⟩ := chooseHeight_dec hj
  have hprec := t_prec_dec ht_min
  obtain ⟨model⟩ := G.w148654
  obtain ⟨A⟩ := w811547 model
  obtain ⟨d⟩ := w378748 A
  have hc2000 := w403962.w233010.w619976.w196616 d
  have hQ100 : 100 ≤ Q_dec := le_trans (by decide) (Q_dec_bounds).1
  obtain ⟨bounds, count⟩ := Cutoff.gridRondo sizes124 hQ100 hprec
  obtain ⟨S, hb, hsizes, _⟩ :=
    Levels.levelsRondo hc2000 sizes124 (Residue.rondo d hc2000 sizes124) _ bounds count
  have hD : S.w199728 * 792 * 256 ≤ (S.lam : ℝ) / (Q_dec : ℝ) ^ 22 := by
    have bound : 1584 * 256 * (Q_dec : ℝ) ^ 22 ≤ t ^ 2 := by
      have h1024 : (1024 * (Q_dec : ℝ) ^ 11) ^ 3 ≤ t ^ 3 := by
        convert hprec using 1; ring
      have h1 : 1024 * (Q_dec : ℝ) ^ 11 ≤ t :=
        le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) sizes124.pos.le h1024
      calc 1584 * 256 * (Q_dec : ℝ) ^ 22 ≤ (1024 * (Q_dec : ℝ) ^ 11) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have cp := hb.w199728.2
    have two : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
      rw [Nat.cast_ofNat, ← sq, Real.sqrt_sq (by norm_num)]
    rw [two] at cp
    have qpos := Q_dec_pos
    have tpos := sizes124.pos
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cp (by norm_num : (0 : ℝ) ≤ 792))
      (by norm_num : (0 : ℝ) ≤ 256)).trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_left bound S.lam.coe_nonneg)
  have p : ParamsDec S J t Q_dec (1 / t) :=
    { num := budgetAt_of_budget hb
      hlvl := ⟨by have := sizes124.pos; positivity,
        (div_le_one sizes124.pos).2 sizes124.one⟩
      sizes := hsizes
      ht := sizes124.lower (by decide : 123 ≤ 124)
      hQ := le_trans (by decide) (Q_dec_bounds).1
      upper := (Q_dec_bounds).2.trans (Nat.pow_le_pow_right (by decide) (by decide))
      prec := hprec
      hD := hD }
  exact required_dec hb p ht_min

#print axioms estimate_dec

end WindowTransferDec
end ErdosWoods.Three.Decoupled
