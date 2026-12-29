import Three.Decoupled.Terminal
import Three.Decoupled.Coupling
import Three.Charts.Split
import Three.Precision.Errors
import P.M11911
import P.M40186
import P.M86149
import P.M98575
import P.M99090

/-!
# Decoupled arithmetic query bounds and `SplitLatticeData` construction

Combines `SupplyMass`, `PrimeLiftDec`, and `step_fine` / `step_coarse_sigma` to prove:
- `ideal_dec`, `average_dec`, `choose_dec`: downward level window of width `12051 * spread * u_0 * σ` and lower slope
  `-(874395 / 367525000 * u_0 * σ * J)` under `Charts.DisjWeight`.
- `evaluate_dec`, `upper_dec`, `lower_dec`, `sub_box_dec`, `matrix_dec`, `liouville_dec`,
  `factor_dec`, `reduce_dec`.
- `splitLattice_of_queries`: packages the resulting estimates into `Charts.SplitLatticeData`
  with `(ε_up, ε_low, ε_add, ε_fac, ε_liou) = (85/100000, 354/100000, 1/100000, 96100, liouWidth) * u_0` and
  absolute reduction tolerance `4821 * u_0` and one-sided tolerance `u_0 / 500`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled

open w357961 w357961.w075803 w357961.w903466 w439130 w439130.E
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)

def matWidth (sqrt_ws : ℕ) : ℕ := 4 * sqrt_ws + 244

def liouWidth (sqrt_ws : ℕ) : ℕ := 2 * matWidth sqrt_ws + 2400000

section QueryDefs
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Scale the averaging window by the standard deviation of its own row,
with a unit floor and the original full-width cap. -/
def spread (K : w444176 d 2) {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ × Fin 2 → ℝ≥0) : ℝ :=
  min 6 (max 1 (w982958.w530450 K.level w 0 / K.w338779))

lemma one_le_spread (K : w444176 d 2) {σ : Type} [Fintype σ] [DecidableEq σ]
    (w : σ × Fin 2 → ℝ≥0) : 1 ≤ spread K w :=
  le_min (by norm_num) (le_max_left _ _)

/-- Terminal charge varies with the uncovered coordinates of a row. -/
def slopeRate {dep : ι → ℕ} (s : w036615 dep → ℝ≥0) :=
  min (85 / 100) (25 / 100 + 376 / 1000 * lost s)

lemma slopeRate_nonneg {dep : ι → ℕ} (s : w036615 dep → ℝ≥0) : 0 ≤ slopeRate s := by
  have := lost_nonneg (s := s)
  unfold slopeRate
  positivity

structure RepChoiceDec {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} {k_sym k_sym_fine : ℕ}
    (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (u_0 e_small H_supply : ℝ) where
  rep : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → A.M.F
  level : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.w152852 (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → Charts.DisjWeight s t →
    K.w077889 (rep s t) ∧
    K.w876224 a.frame (G.wt dep s t) (rep s t)
      (e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ))) 100 1 ∧
    K.w876224 a.frame (G.wt dep s t) (rep s t) (K.rowRadius 33) 100 1 ∧
    d.D (rep s t) ≤ K.w557612 a.w683768 (G.wt dep s t) + H_supply * K.w014017 ^ 2 * K.J ∧
    w225675 (rep s t).w219048 ≤ 87 / 25 * K.w014017 ∧
    w620020.w680012 d a.q a.Λ (rep s t) ≤
      (H_supply + (2 / 10000 + 376 / 1000 * lost s) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J
  level_bounds : ∀ s t b,
    b * K.w338779 - 73000 * (u_0 * K.w338779) ≤ level s t b ∧ level s t b ≤ b * K.w338779 + 3241 * (u_0 * K.w338779)
  level_below : ∀ s t b, level s t b ≤ b * K.w338779
  level_spread : ∀ s t b,
    |(level s t b : ℝ) - b * K.w338779| ≤ 12051 * spread K (G.wt dep s t) * (u_0 * K.w338779)
  level_slope : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → Charts.DisjWeight s t →
    -(slopeRate s * 10287 / 3675250 * u_0 * K.w338779 * K.J) ≤
      w620020.w653858 d a.q a.Λ ((rep s t).step (level s t b))

namespace RepChoiceDec
variable {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} {k_sym k_sym_fine : ℕ}
  {a : PrimeLiftDec K dep τ k_sym k_sym_fine} {u_0 e_small H_supply : ℝ}
  (V : RepChoiceDec a u_0 e_small H_supply)

def evalAtom (x : G.v995607 dep (ι → ℤ)) : A.M.Sub Unit :=
  w620020.w861925 A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def modAtom (x : G.v995607 dep (ι → ℤ)) : w539527 A 2 (w536022 dep) :=
  a.w696550 x.y x.s x.t (V.level x.s x.t x.β)

end RepChoiceDec

structure QueryParams (K : w444176 d 2) (k_sym k_sym_fine w_single sqrt_ws : ℕ)
    (u_0 e_small H_supply radius_dec ε_step C_gap : ℝ) : Prop where
  hu0_pos : 0 < u_0
  hmat_u0 : ((4 * sqrt_ws + 50000 : ℕ) : ℝ) * u_0 ≤ 1
  hu0_sigma : 400000 ≤ u_0 * K.w338779
  hH_small : H_supply ≤ 1 / 25 / (K.Q : ℝ) ^ 11
  hH_le : H_supply ≤ 1 / (K.Q : ℝ) ^ 11
  hS_u0 : 61 * (667 / 250) / (K.Q : ℝ) ^ 11 ≤ 3240 * (635 / 1000) * u_0 ^ 2
  hk3 : 2 * k_sym ≤ 10 * K.Q
  hw_q9 : w_single * 4 ≤ K.Q ^ 9
  hw_sqrt : w_single ≤ sqrt_ws ^ 2
  hrad_pos : 0 < radius_dec
  hC : 285 / 10 ≤ C_gap
  hε_pos : 0 < ε_step
  hq60_ε : 100 / (K.Q : ℝ) ^ 60 ≤ ε_step
  hq22_u0 : 1 / (K.Q : ℝ) ^ 22 ≤ 1 / 1000 * u_0
  hq10_u0 : 60 / (K.Q : ℝ) ^ 10 ≤ 1 / 200000 * u_0
  hsmall_gap : RelativeGap K C_gap ε_step
  hε_small : ε_step ≤ 1 / 100
  herr_gap : (3675 / 1000 * e_small / (6780 / 10000 * K.w014017 * ε_step)) ^ 2 ≤ ε_step / 3
  hrow_rad : ε_step + 1 / (K.Q : ℝ) ^ 60 ≤ radius_dec ^ 2
  hup_k : 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 / (2 : ℝ) ^ k_sym_fine ≤
    1 / 200000 * u_0 * K.w338779
  hup_rad : normRateFine K.Q k_sym_fine * K.w014017 * radius_dec ≤ 84 / 100000 * u_0 * K.w338779
  hmat_rad : normRateDec K.Q k_sym * K.w014017 * radius_dec ≤ 3 / 2 * u_0 * K.w338779

namespace QueryParams
variable {K : w444176 d 2} {k_sym k_sym_fine w_single sqrt_ws : ℕ}
  {u_0 e_small H_supply radius_dec ε_step C_gap : ℝ}

theorem u0_sigma_one
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    1 ≤ u_0 * K.w338779 :=
  le_trans (by norm_num) qp.hu0_sigma

theorem normRate_le_q8 (h : ValidBase K)
    (_qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    normRateDec K.Q k_sym ≤ (K.Q : ℝ) ^ 8 := by
  unfold normRateDec
  have hsq_le : Real.sqrt (K.Q : ℝ) ≤ K.Q := by
    rw [Real.sqrt_le_left h.w955518.le]; nlinarith [h.w521076]
  have hq105 : (105 : ℝ) ≤ K.Q := by
    exact_mod_cast (show 105 ≤ K.Q from le_trans (by decide) h.largeQ)
  calc 21 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q)
      ≤ 21 * (5 * K.Q) * ((K.Q : ℝ) ^ 5 * K.Q) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · linarith only [h.w521076]
        · exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 105 * (K.Q : ℝ) ^ 7 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hq105 (h.w108856 7).le
    _ = (K.Q : ℝ) ^ 8 := (pow_succ' _ 7).symm

theorem w11_le_wu (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    100 * K.w717789 11 ≤ 1 / 100000 * (u_0 * K.w338779) := by
  have h10 : 100 * K.w717789 11 ≤ K.w717789 10 := h.w057182 (by decide)
  have hLσ : K.w014017 ≤ 2 * K.w338779 := by linarith [h.w797536.1, h.w355061]
  have h2 : K.w717789 10 ≤ (60 / (K.Q : ℝ) ^ 10) * K.w338779 := by
    rw [K.w057680]
    calc K.w014017 / (K.Q : ℝ) ^ 10 ≤ (60 * K.w338779) / (K.Q : ℝ) ^ 10 :=
          div_le_div_of_nonneg_right (by linarith [h.w604020]) (h.w108856 10).le
      _ = (60 / (K.Q : ℝ) ^ 10) * K.w338779 := by ring
  have h3 : (60 / (K.Q : ℝ) ^ 10) * K.w338779 ≤ (1 / 200000 * u_0) * K.w338779 :=
    mul_le_mul_of_nonneg_right qp.hq10_u0 h.w604020.le
  have hpos : 0 < u_0 * K.w338779 := mul_pos qp.hu0_pos h.w604020
  linarith

theorem w10_le_wu (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    K.w717789 10 ≤ 1 / 1000 * (u_0 * K.w338779) := by
  have hLσ : K.w014017 ≤ 2 * K.w338779 := by linarith [h.w797536.1, h.w355061]
  have h2 : K.w717789 10 ≤ (60 / (K.Q : ℝ) ^ 10) * K.w338779 := by
    rw [K.w057680]
    calc K.w014017 / (K.Q : ℝ) ^ 10 ≤ (60 * K.w338779) / (K.Q : ℝ) ^ 10 :=
          div_le_div_of_nonneg_right (by linarith [h.w604020]) (h.w108856 10).le
      _ = (60 / (K.Q : ℝ) ^ 10) * K.w338779 := by ring
  have h3 : (60 / (K.Q : ℝ) ^ 10) * K.w338779 ≤ (1 / 200000 * u_0) * K.w338779 :=
    mul_le_mul_of_nonneg_right qp.hq10_u0 h.w604020.le
  have hpos : 0 < u_0 * K.w338779 := mul_pos qp.hu0_pos h.w604020
  linarith

theorem q11_L2_le_wu2 (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 ≤ (10287 / 305) * (u_0 * K.w338779) ^ 2 := by
  have hL2 := h.L2_le_sigma2
  have h1 : 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 ≤
      (667 / 250 / (K.Q : ℝ) ^ 11) * K.w338779 ^ 2 := by
    have hq := (h.w108856 11).le
    calc 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2
        ≤ 1 / (K.Q : ℝ) ^ 11 * (667 / 250 * K.w338779 ^ 2) :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = (667 / 250 / (K.Q : ℝ) ^ 11) * K.w338779 ^ 2 := by ring
  have h2 : 667 / 250 / (K.Q : ℝ) ^ 11 ≤ (10287 / 305) * u_0 ^ 2 := by
    have := qp.hS_u0
    rw [div_eq_mul_inv] at this ⊢
    linarith
  calc 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2
      ≤ (667 / 250 / (K.Q : ℝ) ^ 11) * K.w338779 ^ 2 := h1
    _ ≤ ((10287 / 305) * u_0 ^ 2) * K.w338779 ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = (10287 / 305) * (u_0 * K.w338779) ^ 2 := by ring

end QueryParams
end QueryDefs

section IdealAndAverage
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} {k_sym k_sym_fine w_single sqrt_ws : ℕ}
  {u_0 e_small H_supply radius_dec ε_step C_gap : ℝ}

theorem ideal_dec (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16) (supply : SupplyMass K e_small H_supply)
    (s t : w036615 dep → ℝ≥0) :
    ∃ y : A.M.F, A.w152852 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → Charts.DisjWeight s t →
      K.w077889 y ∧
      K.w876224 a.frame (G.wt dep s t) y
      (e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ))) 100 1 ∧
      K.w876224 a.frame (G.wt dep s t) y (K.rowRadius 33) 100 1 ∧
      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + H_supply * K.w014017 ^ 2 * K.J ∧
      w225675 y.w219048 ≤ 87 / 25 * K.w014017 ∧
      w620020.w680012 d a.q a.Λ y ≤ (H_supply + (2 / 10000 + 376 / 1000 * lost s) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J) := by
  by_cases hcond : (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ Charts.DisjWeight s t
  swap
  · exact ⟨0, h.rank_zero.1, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  obtain ⟨hst, hdisj⟩ := hcond
  have small : ∑ x, (G.wt (n := 2) dep s t x : ℝ) ≤ 16 := wt_sum_tight h16 s t hst hdisj
  have sum22 : ∑ x, (G.wt (n := 2) dep s t x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 :=
    small.trans ((by norm_num : (16 : ℝ) ≤ 106).trans
      (le_mul_of_one_le_right (by norm_num) (h.w429866 22)))
  have hcard4 : 4 * Fintype.card (w536022 dep) ≤ 100 * K.Q ^ 11 := by
    have h11 := h.w118401.trans (Nat.le_self_pow (by decide : 11 ≠ 0) K.Q)
    simp only [w536022, Fintype.card_prod, Fintype.card_bool]
    omega
  obtain ⟨y, regular, -, extra⟩ := supply a.frame a.w683768 (G.wt dep s t)
    (fun α => ⟨(a.size α).1, w776761.2.1 a.frame a.w683768 0 a.w024166 α⟩)
    hcard4 sum22
  obtain ⟨hy_small, hy_33, hDy⟩ := extra small
  have frame := (h.frame_good (Z' := a.frame) 1 a.w024166
    (fun α => (a.size α).2) (h.card_bounds hs).2.2).2.1
  have hc : 1 + 1 ≤ K.Q ^ 59 := by
    have := h.w811410 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at this; omega
  have norm := (abs_le.mp (h.rep_metric frame hy_33 hy_33 (by norm_num) (by norm_num) hc).2.2.1).2
  have range : w982958.w530450 K.level (G.wt dep s t) 0 ≤ 347 / 100 * K.w014017 := by
    simpa using wt_norm_tight h h16 1 s t hst hdisj
  have gap : K.rowRadius 33 ≤ 1 / 200 * K.w014017 := by
    have h0 : 100 * K.w717789 33 ≤ K.w014017 := by
      simpa [K.w346492] using h.w057182 (i := 0) (j := 33) (by decide)
    unfold w444176.rowRadius
    linarith [h.w978070 33]
  have hy' : K.w876224 a.frame (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y
      ((1 : ℕ) * K.w717789 33) 10 (K.Q ^ 10) := by
    simpa using h.rep_mono hy_33 (h.radius_le 33) (by decide) (h.w037240 10)
  have slope := a.lower_dec 1 s t y one_pos hst hy'
  simp only [Nat.cast_one, one_mul] at slope
  have eq2 : (2 / 10000 + 376 / 1000 * lost s) * K.w717789 11 * K.w014017 * K.J =
      ((2 / 10000 + 376 / 1000 * lost s) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J := by
    rw [K.w057680]; ring
  have eqH : H_supply * K.w014017 ^ 2 * K.J + ((2 / 10000 + 376 / 1000 * lost s) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J =
      (H_supply + (2 / 10000 + 376 / 1000 * lost s) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J := by ring
  refine ⟨y, hy_33.1.1, fun _ _ => ⟨regular, hy_small, hy_33, hDy, ?_, ?_⟩⟩
  · linarith only [norm, range, gap, h.w355061]
  · unfold w620020.w680012
    linarith only [hDy, slope, eq2, eqH]

theorem average_dec (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (w : w536022 dep × Fin 2 → ℝ≥0) (x : A.M.F) (b loss rate : ℝ) (hrate : 0 ≤ rate)
    (hx : K.w876224 a.frame w x (K.w717789 33) 100 1)
    (hn : 34 / 100 * w225675 x.w219048 + (41 / 1000 + loss) * K.w014017 ≤ rate * spread K w * K.w014017)
    (hD : w620020.w680012 d a.q a.Λ x ≤ (H_supply + (2 / 10000 + loss) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J) :
    ∃ l : ℤ, b - 73000 * (u_0 * K.w338779) ≤ l ∧ l ≤ b + 3241 * (u_0 * K.w338779) ∧
      (l : ℝ) ≤ b ∧
      |(l : ℝ) - b| ≤ 12051 * spread K w * (u_0 * K.w338779) ∧
      -(rate * 10287 / 3675250 * u_0 * K.w338779 * K.J) ≤ w620020.w653858 d a.q a.Λ (x.step l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w546358, hComp⟩ :=
    v288354.w819794 w776761 w464206 w982958.w485728
  have hw1 : 1 ≤ u_0 * K.w338779 := qp.u0_sigma_one
  let U := spread K w
  have hU : 1 ≤ U := one_le_spread _ _
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hU4 : U ≤ 6 := min_le_left _ _
  have hwu : 0 < u_0 * K.w338779 := zero_lt_one.trans_le hw1
  have huL : 12050 * U * (u_0 * K.w338779) ≤ 80000 * (u_0 * K.w338779) := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hU4]) hwu.le
  set L : ℕ := ⌈12050 * U * (u_0 * K.w338779)⌉₊
  have hL_lo : 12050 * U * (u_0 * K.w338779) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12050 * U * (u_0 * K.w338779))
  have hL_pos : 0 < L := Nat.ceil_pos.2 (by positivity)
  have hL_ρ : L ≤ K.ρ := by
    refine Nat.ceil_le.2 ?_
    have hσL : 8 * K.w338779 ≤ 5 * K.w014017 := by
      have h₂ := h.w001460.2.2
      rw [← h.w877700] at h₂
      nlinarith only [h₂, sq_nonneg K.w014017, h.w355061]
    have hu_3240 : 50000 * u_0 ≤ 1 := by
      have hle : (50000 : ℝ) ≤ ((4 * sqrt_ws + 50000 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_add_left 50000 (4 * sqrt_ws))
      exact (mul_le_mul_of_nonneg_right hle qp.hu0_pos.le).trans qp.hmat_u0
    refine huL.trans ?_
    calc 80000 * (u_0 * K.w338779) = (50000 * u_0) * (8 * K.w338779 / 5) := by ring
      _ ≤ K.w014017 := by linarith only [hσL, mul_le_mul_of_nonneg_right hu_3240 h.w604020.le]
      _ ≤ K.ρ := h.low.2.2.2
  let start := b - 12051 * U * (u_0 * K.w338779)
  obtain ⟨hfin, w833458, w252782⟩ := hx.1
  obtain ⟨hrf, w573582, w288570, hrn, -, c, hc1, w009678, w469651⟩ :=
    w620020.w805959.w299195 A d a.q a.Λ x (1 * K.ρ) L ⌊start⌋ a.w907786 hfin w833458 hL_pos
  set r := w875043.w433116 ((⌊start⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr : K.w113098 2 r :=
    ⟨hrf, w573582.mono (by omega), by push_cast at w252782 ⊢; linarith [h.w578368]⟩
  have w305054 : v288354.w836350 K.level a.frame r (K.w717789 33) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine w546358 K.level a.frame r _ _ _ _ _ _ (hComp K.level a.frame x _ _ _ _
      (w875043.w493508 _ _) (w875043.w926925 _ _) (h.rep_forget hx)) le_rfl ?_ ?_
    · push_cast; linarith [h.w987722.1]
    · push_cast; nlinarith [h.w837146, h.w429866 10]
  have htop := a.top_sharp r _ (h.rank_to410513 hr
    (le_trans (by norm_num) (h.w118401.trans (Nat.le_self_pow (by norm_num) _))))
    (h.w978070 33).le w305054
  have hJ := h.w705503
  have hLJ0 : 0 ≤ K.w014017 ^ 2 * K.J := by positivity
  have hq11_LJ_nn : 0 ≤ 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J := by
    have := h.w108856 11; positivity
  have short : ∀ j, 12 < j → 10000 * K.w717789 j ≤ K.w717789 11 := by
    intro j hj
    linarith only [h.w057182 hj, h.w057182 (i := 11) (j := 12) (by decide)]
  have t2 : 10000 * (normRateDec K.Q k_sym * K.w014017 * K.J * K.w717789 33) ≤
      1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J := by
    have hr8 := qp.normRate_le_q8 h
    have h25 : (K.Q : ℝ) ^ 8 * K.w717789 33 = K.w717789 25 := h.w257874 rfl
    calc 10000 * (normRateDec K.Q k_sym * K.w014017 * K.J * K.w717789 33)
        ≤ 10000 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J * K.w717789 33) := by
          have := h.w355061; have := (h.w978070 33).le; gcongr
      _ = (10000 * K.w717789 25) * (K.w014017 * K.J) := by rw [← h25]; ring
      _ ≤ K.w717789 11 * (K.w014017 * K.J) :=
          mul_le_mul_of_nonneg_right (short _ (by decide)) (by have := h.w355061; positivity)
      _ = 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J := by rw [K.w057680]; ring
  have t3 : 10000 * (K.w717789 40 * K.J) ≤ 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J := by
    calc 10000 * (K.w717789 40 * K.J) ≤ (10000 * K.w717789 40) * (K.w014017 * K.J) := by
          nlinarith [mul_le_mul_of_nonneg_left h.w416030 (mul_nonneg (h.w978070 40).le hJ.le)]
      _ ≤ K.w717789 11 * (K.w014017 * K.J) :=
          mul_le_mul_of_nonneg_right (short _ (by decide)) (by have := h.w355061; positivity)
      _ = 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J := by rw [K.w057680]; ring
  have hD3 : w620020.w680012 d a.q a.Λ x ≤ (402 / 10000 + loss) / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J :=
    hD.trans (by
      have := mul_le_mul_of_nonneg_right qp.hH_small hLJ0
      linarith [show (1 / 25 / (K.Q : ℝ) ^ 11 + (2 / 10000 + loss) / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J =
        (402 / 10000 + loss) / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J by ring])
  have hdiff : w620020.w680012 d a.q a.Λ x - w620020.w680012 d a.q a.Λ r ≤
      (rate * 10287 / 305) * U * (u_0 * K.w338779) ^ 2 * K.J := by
    have hbound : 34 / 100 * w225675 r.w219048 + (41 / 1000 + loss) * K.w014017 ≤ rate * U * K.w014017 := by
      change 34 / 100 * w225675 x.w219048 + (41 / 1000 + loss) * K.w014017 ≤ rate * U * K.w014017 at hn
      linarith only [hn, hrn]
    have hwidth := mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (h.w978070 11).le hJ.le)
    have htotal : w620020.w680012 d a.q a.Λ x - w620020.w680012 d a.q a.Λ r ≤
        rate * U * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2) * K.J := by
      have heq : (K.w717789 11 * K.J) * K.w014017 =
          1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J := by rw [K.w057680]; ring
      have heq' := congrArg (fun z => rate * U * z) heq
      have eq3 : (402 / 10000 + loss) / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J =
          (402 / 10000 + loss) * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 * K.J) := by ring
      rw [eq3] at hD3
      have ec := congrArg (fun z => loss * z) heq
      linarith only [hwidth, ec, htop, t2, t3, hD3, heq, heq', hq11_LJ_nn]
    refine htotal.trans ?_
    calc rate * U * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2) * K.J
        ≤ rate * U * ((10287 / 305) * (u_0 * K.w338779) ^ 2) * K.J :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (qp.q11_L2_le_wu2 h) (by positivity)) hJ.le
      _ = (rate * 10287 / 305) * U * (u_0 * K.w338779) ^ 2 * K.J := by ring
  have low : start ≤ c := by
    have : (⌊start⌋ : ℝ) + 1 ≤ c := by exact_mod_cast hc1
    linarith only [this, Int.lt_floor_add_one start]
  have high : (c : ℝ) ≤ start + 12050 * U * (u_0 * K.w338779) + 1 := by
    have : (c : ℝ) ≤ ⌊start⌋ + L := by exact_mod_cast w009678
    change (L : ℝ) < _ at hL_hi
    linarith only [this, Int.floor_le start, hL_hi]
  unfold start at low high
  have hwu' := mul_le_mul_of_nonneg_right hU hwu.le
  have hwu'' := mul_le_mul_of_nonneg_right hU4 hwu.le
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [low, hwu'', hw1]
  · linarith only [high, hwu', hw1]
  · linarith only [high, hwu', hw1]
  · change |(c : ℝ) - b| ≤ 12051 * U * (u_0 * K.w338779)
    rw [abs_le]
    constructor <;> linarith only [low, high, hw1, mul_le_mul_of_nonneg_right hU hwu.le]
  · by_contra hlt
    push Not at hlt
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL_pos
    have h1 : (L : ℝ) * w620020.w653858 d a.q a.Λ (x.step c) <
        -((rate * 10287 / 305) * U * (u_0 * K.w338779) ^ 2 * K.J) := by
      have hm1 : (L : ℝ) * w620020.w653858 d a.q a.Λ (x.step c) <
          (L : ℝ) * -(rate * 10287 / 3675250 * u_0 * K.w338779 * K.J) :=
        mul_lt_mul_of_pos_left hlt hL0
      have hm2 : (L : ℝ) * -(rate * 10287 / 3675250 * u_0 * K.w338779 * K.J) ≤
          (12050 * U * (u_0 * K.w338779)) * -(rate * 10287 / 3675250 * u_0 * K.w338779 * K.J) :=
        mul_le_mul_of_nonpos_right hL_lo
          (neg_nonpos.2 (by have := qp.hu0_pos; have := h.w604020; positivity))
      have heq : (12050 * U * (u_0 * K.w338779)) * -(rate * 10287 / 3675250 * u_0 * K.w338779 * K.J) =
          -((rate * 10287 / 305) * U * (u_0 * K.w338779) ^ 2 * K.J) := by ring
      linarith
    unfold w620020.w680012 at hdiff w469651
    linarith

theorem choose_dec (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K) (hs : w554842 K dep τ)
    (h16 : Fintype.card (w036615 dep) ≤ 16) (supply : SupplyMass K e_small H_supply)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    Nonempty (RepChoiceDec a u_0 e_small H_supply) := by
  choose x ok rep using ideal_dec a h hs h16 supply
  have step : ∀ s t (b : ℝ), ∃ l : ℤ, b * K.w338779 - 73000 * (u_0 * K.w338779) ≤ l ∧
      l ≤ b * K.w338779 + 3241 * (u_0 * K.w338779) ∧
      (l : ℝ) ≤ b * K.w338779 ∧
      |(l : ℝ) - b * K.w338779| ≤ 12051 * spread K (G.wt dep s t) * (u_0 * K.w338779) ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → Charts.DisjWeight s t →
        -(slopeRate s * 10287 / 3675250 * u_0 * K.w338779 * K.J) ≤
          w620020.w653858 d a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases bounded : (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ Charts.DisjWeight s t
    · obtain ⟨_, _, hy33, _, hn, hD⟩ := rep s t bounded.1 bounded.2
      have frame := (h.frame_good (Z' := a.frame) 1 a.w024166
        (fun α => (a.size α).2) (h.card_bounds hs).2.2).2.1
      have hc : 1 + 1 ≤ K.Q ^ 59 := by
        have := h.w811410 (i := 0) (j := 59) (by norm_num)
        rw [pow_zero, mul_one] at this; omega
      have norm := (abs_le.mp (h.rep_metric frame hy33 hy33 (by norm_num) (by norm_num) hc).2.2.1).2
      let w := G.wt (n:=2) dep s t
      have hscaled : 34 / 100 * w225675 (x s t).w219048 + (41 / 1000 + 376 / 1000 * lost s) * K.w014017 ≤
          slopeRate s * spread K w * K.w014017 := by
        have hL := h.w355061
        have hσ : K.w338779 ≤ 613 / 1000 * K.w014017 := by
          have h₂ := h.w001460.2.2
          rw [← h.w877700] at h₂
          nlinarith only [h₂, sq_nonneg K.w014017, hL]
        have gap : K.rowRadius 33 ≤ 1 / 2000 * K.w014017 := by
          have h0 : 100 * K.w717789 11 ≤ K.w014017 := by
            simpa [K.w346492] using h.w057182 (i := 0) (j := 11) (by decide)
          have step := h.w057182 (i := 11) (j := 33) (by decide)
          unfold w444176.rowRadius; linarith only [h0, step, h.w978070 33]
        have ht := lost_nonneg (s := s)
        have hwt := mul_nonneg ht hL.le
        unfold slopeRate
        rcases min_choice (6:ℝ) (max 1 (w982958.w530450 K.level w 0 / K.w338779)) with e | e
        · unfold spread; rw [e]
          rcases min_choice (85 / 100 : ℝ) (25 / 100 + 376 / 1000 * lost s) with e' | e' <;>
            rw [e'] <;> linarith only [hn,hL,hwt,mul_le_mul_of_nonneg_right
              (lost_le_five a.depth_count.le s (fun β => (bounded.1 β).1)) hL.le]
        · let U := max 1 (w982958.w530450 K.level w 0 / K.w338779)
          have hl : 1 ≤ U := le_max_left _ _
          have hr : w982958.w530450 K.level w 0 ≤ U * K.w338779 :=
            (div_le_iff₀ h.w604020).mp (le_max_right _ _)
          change w225675 (x s t).w219048 - w982958.w530450 K.level w 0 ≤ _ at norm
          unfold spread; rw [e]
          have ch := lost_charge h a.depth_count.le s t (zero_le_one.trans hl) hr
          rcases min_choice (85 / 100 : ℝ) (25 / 100 + 376 / 1000 * lost s) with e' | e' <;>
            rw [e'] <;> linarith only [hr, norm, gap, mul_le_mul_of_nonneg_right ch hL.le,
              mul_le_mul_of_nonneg_left hσ (zero_le_one.trans hl), mul_le_mul_of_nonneg_right hl hwt,
              mul_le_mul_of_nonneg_right hl hL.le, hL]
      obtain ⟨l, hl⟩ := average_dec a h qp _ _ (b * K.w338779) (376 / 1000 * lost s)
        (slopeRate s) (slopeRate_nonneg s) (h.rep_mono hy33 (h.radius_le 33) le_rfl le_rfl) hscaled hD
      exact ⟨l, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, fun _ _ => hl.2.2.2.2⟩
    · refine ⟨⌊b * K.w338779⌋, ?_, ?_, Int.floor_le _, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ bounded⟩
      linarith only [Int.lt_floor_add_one (b * K.w338779), qp.u0_sigma_one]
      linarith [Int.floor_le (b * K.w338779), qp.u0_sigma_one]
      have hu := mul_le_mul_of_nonneg_right (one_le_spread K (G.wt dep s t))
        (mul_pos qp.hu0_pos h.w604020).le
      rw [abs_le]
      constructor <;> linarith only [hu, Int.lt_floor_add_one (b * K.w338779), Int.floor_le (b * K.w338779), qp.u0_sigma_one]
  choose cut low high below span slope using step
  exact ⟨⟨x, cut, ok, rep, fun s t b => ⟨low s t b, high s t b⟩, below, span, slope⟩⟩

end IdealAndAverage

section QueryEstimates
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0} {k_sym k_sym_fine w_single sqrt_ws : ℕ}
  {u_0 e_small H_supply radius_dec ε_step C_gap : ℝ}
  {a : PrimeLiftDec K dep τ k_sym k_sym_fine}

open private w824376 w770684 from P.M86149
open private w197417 w637068 from P.M11911
open private w540759 w962822 w774405 w819358 w783825 from P.M40186
open private w227047 w209821 w253472 from P.M99090

private theorem rep_shift_small (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    {g : w354531} {z : ι → ℤ} {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hdisj : Charts.DisjWeight s t)
    (hoff : w587580 (w982874 g a.frame) (G.v099498 dep z a.frame) K.π) :
    K.w876224 (G.v099498 dep z a.frame) (G.wt dep s t) (g • V.rep s t)
      (e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ))) 90 1 :=
  h.rep_mono (h.rep_approx (i := 99) hoff
    (h.rep_smul g a.w024166.1 (V.rep_spec s t hst hdisj).2.1)) le_rfl (by norm_num) le_rfl

private theorem rep_shift_33 (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    {g : w354531} {z : ι → ℤ} {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hdisj : Charts.DisjWeight s t)
    (hoff : w587580 (w982874 g a.frame) (G.v099498 dep z a.frame) K.π) :
    K.w876224 (G.v099498 dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.rep s t)
      ((1 : ℕ) * (2 * K.rowRadius 33)) 90 1 := by
  have := h.rep_mono (h.rep_approx (i := 99) hoff
    (h.rep_smul g a.w024166.1 (V.rep_spec s t hst hdisj).2.2.1))
    (show K.rowRadius 33 ≤ 2 * K.rowRadius 33 by linarith only [h.radius_pos 33])
    (by norm_num : 90 ≤ 99) le_rfl
  simpa using this

private theorem step_move_fine (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (g : w354531) (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (l : ℤ)
    (hw : w092124 s t) (htight : Charts.TightWeight s t)
    (hoff : w587580 (w982874 g a.frame) (G.v099498 dep z a.frame) K.π) :
    a.w122264 (w620020.w861925 A g ((V.rep s t).step l)) (a.w696550 z s t l) ε_step 3 ∧
      (s ≤ t → a.w122264 (w620020.w861925 A g ((V.rep s t).step l))
        (a.w696550 0 s t l) ε_step 3) := by
  have hy := rep_shift_small V h hw.1 htight.1 hoff
  refine ⟨(a.step_fine h hs h16 hcoup z s t (g • V.rep s t) l hw htight hy
      qp.hC qp.hε_pos qp.hsmall_gap qp.hε_small qp.herr_gap).mono_dec h
        (mul_le_of_le_one_left qp.hε_pos.le (Charts.rowCost_le s t)) le_rfl, fun hle => ?_⟩
  have hy0 : K.w876224 (G.v099498 dep (0 : ι → ℤ) a.frame) (G.wt dep s t) (g • V.rep s t)
      (e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ))) 90 1 := by
    have hy1 : K.w876224 (G.v099498 dep z a.frame) (((1 : ℕ) : ℝ≥0) • G.wt dep s t)
        (g • V.rep s t)
      (e_small * max 1 (∑ x, (G.wt (n := 2) dep s t x : ℝ))) 90 1 := by simpa using hy
    have hy2 := (w444176.w067947 _ (0 : ι → ℤ) s t _ _ _ _ _ fun β => Or.inr rfl).2
      ((w444176.w067947 _ z s t _ _ _ _ _ fun β => Or.inl (hle β)).1 hy1)
    simpa using hy2
  exact (a.step_fine h hs h16 hcoup (0 : ι → ℤ) s t (g • V.rep s t) l hw htight hy0
    qp.hC qp.hε_pos qp.hsmall_gap qp.hε_small qp.herr_gap).mono_dec h
      (mul_le_of_le_one_left qp.hε_pos.le (Charts.rowCost_le s t)) le_rfl

private theorem atom_fine (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (x : G.v995607 dep (ι → ℤ)) (hx : a.w736792 x) :
    a.w122264 (V.evalAtom x) (V.modAtom x) (Charts.rowCost x.s x.t * ε_step) 3 :=
  a.step_fine h hs h16 hcoup x.y x.s x.t (a.move x.y • V.rep x.s x.t) (V.level x.s x.t x.β)
    hx.2.1 hx.2.2 (rep_shift_small V h hx.2.1.1 hx.2.2.1 (a.w299417 x.y hx.1))
    qp.hC qp.hε_pos qp.hsmall_gap qp.hε_small qp.herr_gap

private theorem atom_coarse (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (x : G.v995607 dep (ι → ℤ)) (hx : a.w736792 x) :
    a.w122264 (V.evalAtom x) (V.modAtom x) (1 / (K.Q : ℝ) ^ 22) 3 := by
  have hy := rep_shift_33 V h hx.2.1.1 hx.2.2.1 (a.w299417 x.y hx.1)
  exact (a.step_coarse h hs 1 1 x.y x.s x.t (a.move x.y • V.rep x.s x.t)
    (V.level x.s x.t x.β) (V.level x.s x.t x.β) 0 one_pos hx.2.1 hx.2.2 hy (by simp)).mono_dec h
    (by simp) le_rfl

private theorem atom_reduce (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (x : G.v995607 dep (ι → ℤ)) (hx : a.w736792 x) :
    a.w122264 (V.evalAtom x) (a.w696550 x.y x.s x.t (x.β * K.w338779)) (48205 / 10 * u_0) 3 := by
  have hoff := a.w299417 x.y hx.1
  let U := spread K (G.wt (n:=2) dep x.s x.t)
  have hup : 1 ≤ U := one_le_spread _ _
  have hσ := h.w604020
  have hU := zero_lt_one.trans_le hup
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.w338779| ≤
      12051 * U * (u_0 * K.w338779) := by
    rw [Nat.cast_one, div_one]
    exact V.level_spread x.s x.t x.β
  have hT := a.step_coarse_scaled h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2.1 hx.2.2
    (rep_shift_33 V h hx.2.1.1 hx.2.2.1 hoff) hl hU (min_le_right _ _)
  refine hT.mono_dec h ?_ le_rfl
  have e : 2 / 5 * (12051 * U * (u_0 * K.w338779)) / (U * K.w338779) = 24102 / 5 * u_0 := by
    field_simp; ring
  rw [e]
  linarith [qp.hq22_u0, qp.hu0_pos]

private theorem evaluate_weighted (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (x : w689164 (G.v995607 dep (ι → ℤ))) (hx : x.v783589 a.w736792)
    (hw : w756867 x ≤ w_single)
    (r : ℝ) (hr : 0 ≤ r) (hcharge : Charts.leafMass (fun i => Charts.rowCost i.s i.t * ε_step) x +
      ((w756867 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60) ≤ w756867 x * r ^ 2) :
    A.v968609 (x.eval V.evalAtom) ∧ -d.deg (x.eval V.evalAtom) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, v288354.w836350 K.level a.frame
        ((N : ℝ≥0) • w560912.v777704 (x.eval V.evalAtom))
        (N * (Real.sqrt (w756867 x) * r)) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : w756867 x * (3 + 1) ≤ K.Q ^ 9 := (Nat.mul_le_mul_right 4 hw).trans qp.hw_q9
  have hc' : ((w756867 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨w601594, w795580, B, hB, w892596⟩ :=
    (PrimeLiftDec.w122264.eval_rows h V.evalAtom V.modAtom (fun i => Charts.rowCost i.s i.t * ε_step) 3 x
      (hx.mono fun i hi => atom_fine V h hs h16 hcoup qp i hi) hc).mono_dec h le_rfl (Nat.sub_le _ _)
  have hfix := a.fix_eval V.modAtom x fun i =>
    a.fix_atom i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨w601594, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.w837146),
      fun P hP w982678 E hE => ?_⟩⟩
  · nlinarith [h.w578368]
  obtain ⟨w158248, hd⟩ := w892596 P hP w982678
  refine ⟨(N : ℝ≥0) • w560912.v777704 (x.eval fun i => V.modAtom i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).v481252 g _ = _
    rw [w058570.w527087, w824376 _ g (hfix P hP w158248 E hE.1 g hg)]
  · rw [v746865.w817772, w903466.v039638, v746865.w006805, NNReal.coe_natCast]
    gcongr
    have hrad_x : 0 ≤ Real.sqrt (w756867 x) * r :=
      mul_nonneg (Real.sqrt_nonneg _) hr
    refine (pow_le_pow_iff_left₀ dist_nonneg hrad_x two_ne_zero).1 ?_
    rw [w560912.w047084.w403311, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact (hd E hE).trans hcharge

private theorem row_total (x : w689164 (G.v995607 dep (ι → ℤ))) :
    Charts.leafMass (fun i => Charts.rowCost i.s i.t) x ≤ (w756867 x : ℝ) := by
  induction x with
  | atom i => simpa only [Charts.leafMass_atom,w756867,Nat.cast_one] using Charts.rowCost_le i.s i.t
  | inf x y ix iy | sup x y ix iy =>
    simpa only [Charts.leafMass,Charts.supLeaves,List.map_append,List.sum_append,w756867,Nat.cast_add]
      using add_le_add ix iy

private theorem scale_rows (x : w689164 (G.v995607 dep (ι → ℤ))) (e : ℝ) :
    Charts.leafMass (fun i => Charts.rowCost i.s i.t * e) x =
      Charts.leafMass (fun i => Charts.rowCost i.s i.t) x * e := by
  induction x with
  | atom i => simp only [Charts.leafMass_atom]
  | inf x y ix iy | sup x y ix iy =>
    simp only [Charts.leafMass,Charts.supLeaves,List.map_append,List.sum_append] at *
    rw [ix,iy,add_mul]

theorem evaluate_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (x : w689164 (G.v995607 dep (ι → ℤ))) (hx : x.v783589 a.w736792)
    (hw : w756867 x ≤ w_single) :
    A.v968609 (x.eval V.evalAtom) ∧ -d.deg (x.eval V.evalAtom) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, v288354.w836350 K.level a.frame
        ((N : ℝ≥0) • w560912.v777704 (x.eval V.evalAtom))
        (N * (Real.sqrt (w756867 x) * radius_dec)) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  refine evaluate_weighted V h hs h16 hcoup qp x hx hw _ qp.hrad_pos.le ?_
  rw [scale_rows]
  have h60 := div_nonneg (by norm_num : (0:ℝ) ≤ 1) (h.w108856 60).le
  linarith only [h60, mul_le_mul_of_nonneg_right (row_total x) qp.hε_pos.le,
    mul_le_mul_of_nonneg_left qp.hrow_rad (Nat.cast_nonneg (α:=ℝ) (w756867 x))]

theorem upper_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (z : ι → ℤ) (x : w689164 (G.v995607 dep (ι → ℤ)))
    (hz : a.v732368 z) (hx : x.v783589 a.w736792) (hw : w756867 x ≤ w_single)
    (thin : Bool)
    (hthin : thin = true → Charts.leafMass (fun i => Charts.rowCost i.s i.t) x ≤ 58/100 * (w756867 x:ℝ)) :
    a.w653858 z (x.eval V.evalAtom) ≤
      Real.sqrt (w756867 x) * (if thin then 78/100 * (85 / 100000 * u_0) else 85 / 100000 * u_0) * (K.w338779 * K.J) := by
  let rate : ℝ := if thin then 77/100 else 1
  let r := rate * radius_dec
  let c := rate * (84 / 100000)
  have hr0 : 0 ≤ rate := by unfold rate; split <;> norm_num
  have hr := mul_nonneg hr0 qp.hrad_pos.le
  have hcharge : Charts.leafMass (fun i => Charts.rowCost i.s i.t * ε_step) x +
      ((w756867 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60) ≤ w756867 x * r ^ 2 := by
    rw [scale_rows]
    have h60 := div_nonneg (by norm_num : (0:ℝ) ≤ 1) (h.w108856 60).le
    have hcount : (0:ℝ) ≤ w756867 x := Nat.cast_nonneg _
    have hc := mul_le_mul_of_nonneg_left qp.hrow_rad hcount
    unfold r rate
    cases thin with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,one_mul]
      linarith only [h60,hc,mul_le_mul_of_nonneg_right (row_total x) qp.hε_pos.le]
    | true =>
      simp only [↓reduceIte, mul_pow]
      have h60' : 100 * (1 / (K.Q:ℝ)^60) ≤ ε_step := by
        rw [← mul_div_assoc,mul_one]; exact qp.hq60_ε
      linarith only [h60,hc,mul_le_mul_of_nonneg_right (hthin rfl) qp.hε_pos.le,
        mul_le_mul_of_nonneg_left h60' hcount, mul_nonneg hcount h60]
  have hrad : normRateFine K.Q k_sym_fine * K.w014017 * r ≤ c * u_0 * K.w338779 := by
    unfold c r
    linarith only [mul_le_mul_of_nonneg_left qp.hup_rad hr0]
  obtain ⟨w601594, w795580, w305054⟩ := evaluate_weighted V h hs h16 hcoup qp x hx hw r hr hcharge
  set T := x.eval V.evalAtom
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • w560912.v777704 T
  have hy : K.w410513 y := (h.indicator_bound 1 w601594 w795580 h.w886673
    (h.rank_mono h.rank_zero zero_le_one)).1
  have hrad_x : 0 ≤ Real.sqrt (w756867 x) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr
  have w800729 : v288354.w836350 K.level a.frame (g⁻¹ • y)
      (Real.sqrt (w756867 x) * r) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine w131692 K.level a.w024166.1 (a.w299417 z hz) ?_
    refine v288354.w348231 w464206 K.level a.frame y _ _ _ _ _ _ (w305054 1)
      (by simp) (by linarith [h.w987722.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.w360916 (by norm_num)) h.w837146
  have htop := a.top_dec_fine _ _ (h.w410513_smul g⁻¹ hy) hrad_x w800729
  have hΛ : (A.pl a.q).w907786 (g • a.Λ) = 0 := (A.w713460 a.q g a.Λ).1.trans a.w907786
  have w637352 := (w620020.w805959.w096544 A d a.q g a.Λ).2.2.1 _ (h.w410513_smul g⁻¹ hy).1
  rw [show A.tow058570.v481252 g (g⁻¹ • y) = y from smul_inv_smul g y,
    (w620020.w805959.w502595 A d a.q _ hΛ).1] at w637352
  have hn : w225675 (g⁻¹ • y).w219048 ≤ 1 := by
    rw [w444176.w969131 g⁻¹ hy.1, w560912.w500733, w889675]
    simpa using w197417 A a.q T
  have hJ := h.w705503
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (w756867 x) :=
    Real.one_le_sqrt.2 (by exact_mod_cast w560388.w779380.w548518 x)
  have hAk_nn : 0 ≤ 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J /
      (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11 * K.J := by
    have := h.w955518; have := h.w355061; have := h.w978070 11; positivity
  have e₁ : (1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J /
      (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11 * K.J) * w225675 (g⁻¹ • y).w219048 ≤
      (1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 /
          (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11) * K.J :=
    (mul_le_of_le_one_right hAk_nn hn).trans_eq (by ring)
  have h40_11 : K.w717789 40 ≤ K.w717789 11 := h.w216088 (by decide)
  have h11_wu := qp.w11_le_wu h
  have e_fix : 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 /
      (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11 + K.w717789 40 ≤
      Real.sqrt (w756867 x) * (1 / 100000 * u_0 * K.w338779) := by
    have h1 : 1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 /
        (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11 + K.w717789 40 ≤
        1 / 100000 * u_0 * K.w338779 := by
      linarith [qp.hup_k, h.w978070 11, mul_pos qp.hu0_pos h.w604020]
    exact h1.trans (le_mul_of_one_le_left
      (by have := qp.hu0_pos; have := h.w604020; positivity) hsq1)
  have e_rad : normRateFine K.Q k_sym_fine * K.w014017 *
      (Real.sqrt (w756867 x) * r) ≤
      Real.sqrt (w756867 x) * (c * u_0 * K.w338779) := by
    calc normRateFine K.Q k_sym_fine * K.w014017 * (Real.sqrt (w756867 x) * r)
        = Real.sqrt (w756867 x) * (normRateFine K.Q k_sym_fine * K.w014017 * r) := by
          ring
      _ ≤ Real.sqrt (w756867 x) * (c * u_0 * K.w338779) :=
          mul_le_mul_of_nonneg_left hrad (Real.sqrt_nonneg _)
  have e₄ := mul_le_mul_of_nonneg_right (add_le_add e_fix e_rad) hJ.le
  have e_eq : (Real.sqrt (w756867 x) * (1 / 100000 * u_0 * K.w338779) +
      Real.sqrt (w756867 x) * (c * u_0 * K.w338779)) * K.J =
      Real.sqrt (w756867 x) * ((1 / 100000 + c) * u_0) * (K.w338779 * K.J) := by ring
  have e_lhs : ((1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 /
      (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11 + K.w717789 40) +
      normRateFine K.Q k_sym_fine * K.w014017 * (Real.sqrt (w756867 x) * r)) * K.J =
      (1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 /
          (2 : ℝ) ^ k_sym_fine + 33 / 100 * K.w717789 11) * K.J +
        normRateFine K.Q k_sym_fine * K.w014017 * K.J *
          (Real.sqrt (w756867 x) * r) + K.w717789 40 * K.J := by ring
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at w637352
  change w620020.w653858 d a.q (g • a.Λ) T ≤ _
  refine le_trans (b := Real.sqrt (w756867 x) * ((1 / 100000 + c) * u_0) * (K.w338779 * K.J)) (by linarith) ?_
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg h.w604020.le hJ.le)
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hu := qp.hu0_pos
  unfold c rate
  cases thin <;> simp only [Bool.false_eq_true,↓reduceIte] <;> linarith only [hu]

private theorem fine_sym_dist (h : ValidBase K) (hs : w554842 K dep τ)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    {T T' : A.M.Sub Unit} {U : w539527 A 2 (w536022 dep)}
    (hT : a.w122264 T U ε_step 3) (hT' : a.w122264 T' U ε_step 3) :
    w919496.v560712 T T' ≤ 2 * radius_dec ^ 2 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.w811410 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this; omega
  linarith [hT.sym_dec h hs hT' hc, qp.hrow_rad]

private theorem dist_o_pert (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 2 * radius_dec ^ 2) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤
      1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ 92 / 100000 * u_0 * K.w338779 * K.J := by
  have hs : √δ ≤ 1415 / 1000 * radius_dec := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) qp.hrad_pos.le, ?_⟩
    rw [mul_pow]
    linarith only [hδ, sq_nonneg radius_dec]
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ (1415 / 1000 * radius_dec) *
          (1401 / 1000 * ((K.Q : ℝ) ^ 5 * Real.sqrt K.Q) * K.w014017 * K.J) :=
        mul_le_mul hs hr (mul_nonneg w463900 hr0) (mul_nonneg (by norm_num) qp.hrad_pos.le)
    _ ≤ 92 / 100000 * u_0 * K.w338779 * K.J := by
      have b := mul_le_mul_of_nonneg_right qp.hup_rad h.w705503.le
      unfold normRateFine at b
      linarith only [b, mul_pos (mul_pos qp.hu0_pos h.w604020) h.w705503]

lemma untranslated (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (s t : w036615 dep → ℝ≥0) (b : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hw : Charts.DisjWeight s t) :
    -(slopeRate s * 10287 / 3675250 * u_0) ≤
      a.w653858 0 (V.evalAtom ⟨0, s, t, b⟩) / (K.w338779 * K.J) := by
  have he : ∀ T, w620020.w861925 A (a.move 0) T = T := fun T => by
    rw [a.w903153]; exact A.act.one Unit T
  rw [le_div_iff₀ (mul_pos h.w604020 h.w705503)]
  simp only [RepChoiceDec.evalAtom, he]
  simp only [PrimeLiftDec.w653858, a.w903153, one_smul]
  linarith only [V.level_slope s t b hst hw]

lemma base_price (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hu : 0 < u_0) (h16 : Fintype.card (w036615 dep) ≤ 16) (b : ℝ) :
    -(8 * (354 / 100000 * u_0)) ≤ ∑ β : w036615 dep,
      (a.w653858 0 (V.evalAtom (G.w816080.w907786 dep β b)) / (K.w338779 * K.J) +
       a.w653858 0 (V.evalAtom ⟨0, 0, Pi.single β 1, 0⟩) / (K.w338779 * K.J)) := by
  let depth := fun β : w036615 dep => if G.w036615.v879376 β = 1 then (1:ℝ) else 0
  have hs : ∑ β, depth β = 5 := by
    unfold depth
    exact_mod_cast a.depth_count
  refine le_trans (b := ∑ β : w036615 dep, -(144 / 100000 * u_0 + depth β * (104 / 100000 * u_0))) ?_ ?_
  · rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, hs,
      Finset.card_univ, nsmul_eq_mul]
    have hw : (Fintype.card (w036615 dep) : ℝ) ≤ 16 := by exact_mod_cast h16
    linarith only [hu, mul_le_mul_of_nonneg_right hw hu.le]
  apply Finset.sum_le_sum
  intro β _
  have hβ : ∀ γ, (Pi.single β 1 : w036615 dep → ℝ≥0) γ ≤ 1 := fun γ => by
    rw [Pi.single_apply]; split <;> simp
  have hp := untranslated V h _ _ b (fun γ => ⟨hβ γ, hβ γ⟩) (Charts.TightWeight.single_pair β).1
  have hz := untranslated V h 0 _ 0 (fun γ => ⟨show (0 : ℝ≥0) ≤ 1 by simp, hβ γ⟩) (Charts.TightWeight.zero_single β).1
  have hsingle : lost (Pi.single β 1) = depth β := by
    unfold lost
    rw [Finset.sum_eq_single β]
    · simp [depth]
    · intro γ _ ne; simp [Pi.single_eq_of_ne ne]
    · simp
  unfold slopeRate at hp hz
  rw [hsingle] at hp
  rw [lost_zero] at hz
  unfold G.w816080.w907786
  unfold depth at hp ⊢
  by_cases e : β.v879376 = 1 <;> norm_num [e] at hp hz ⊢ <;> linarith only [hp,hz,hu]

theorem lower_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (z : ι → ℤ) (x : G.v995607 dep (ι → ℤ)) (hz : a.v732368 z) (hx : a.w736792 x)
    (w869464 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ w874569 K a.q a.w734448 x.y)) :
    -(354 / 100000 * u_0 * (K.w338779 * K.J)) ≤ a.w653858 z (V.evalAtom x) := by
  obtain ⟨hxa, hW, htight⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have w985800 : -(874395 / 367525000 * u_0 * K.w338779 * K.J) ≤ w620020.w653858 d a.q a.Λ T₀ := by
    have hrs : slopeRate x.s ≤ 85 / 100 := min_le_left _ _
    have hp := mul_pos (mul_pos qp.hu0_pos h.w604020) h.w705503
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hrs hp.le])
      (V.level_slope x.s x.t x.β hW.1 htight.1)
  have w824459 : a.v732368 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity
  have w313712 : ∀ T, w620020.w861925 A (a.move 0) T = T := fun T => by
    rw [a.w903153]; exact A.act.one Unit T
  have w592256 := step_move_fine V h hs h16 hcoup qp
  have w404670 := w592256 (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW htight (a.w299417 0 w824459)
  simp only [w313712] at w404670
  have hinv : ∀ g : w354531, w620020.w653858 d a.q (g • a.Λ) (w620020.w861925 A g T₀) =
      w620020.w653858 d a.q a.Λ T₀ :=
    fun g => (w620020.w805959.w096544 A d a.q g a.Λ).2.1 T₀ w404670.1.1
  have w795580 : ∀ g : w354531, d.deg (w620020.w861925 A g T₀) = d.deg T₀ :=
    fun g => d.act g T₀ w404670.1.1
  have hJ := h.w705503
  have hw10_J : K.w717789 10 * K.J ≤ 1 / 200000 * u_0 * K.w338779 * K.J := by
    have hLσ : K.w014017 ≤ 2 * K.w338779 := by linarith [h.w797536.1, h.w355061]
    have h1 : K.w717789 10 ≤ (60 / (K.Q : ℝ) ^ 10) * K.w338779 := by
      rw [K.w057680]
      calc K.w014017 / (K.Q : ℝ) ^ 10 ≤ (60 * K.w338779) / (K.Q : ℝ) ^ 10 :=
            div_le_div_of_nonneg_right (by linarith [h.w604020]) (h.w108856 10).le
        _ = (60 / (K.Q : ℝ) ^ 10) * K.w338779 := by ring
    exact mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_right qp.hq10_u0 h.w604020.le)) hJ.le
  have hpos_wuJ : 0 < u_0 * K.w338779 * K.J := mul_pos (mul_pos qp.hu0_pos h.w604020) hJ
  change -(354 / 100000 * u_0 * (K.w338779 * K.J)) ≤
    w620020.w653858 d a.q (a.move z • a.Λ) (w620020.w861925 A (a.move x.y) T₀)
  rcases w869464 with hy | ⟨hy, hst⟩ | ⟨w333658, w387345⟩
  · rw [hy, hinv]; linarith
  · rw [hy, w313712]
    have hd := fine_sym_dist h hs qp
      ((w592256 (a.move z) z x.s x.t (V.level x.s x.t x.β) hW htight (a.w299417 z hz)).2 hst)
      (w404670.2 hst)
    have hc := w637068 d ((A.w713460 a.q (a.move z) a.Λ).1.trans a.w907786)
      (w795580 (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) v887503.o = dist a.Λ v887503.o := by
      calc dist (a.move z • a.Λ) v887503.o
          = dist (a.move z • a.Λ) (a.move z • (v887503.o : A.X a.q)) := by
            rw [(A.w713460 a.q (a.move z) v887503.o).2]
        _ = dist a.Λ v887503.o := dist_smul _ _ _
    have hm := dist_o_pert h qp hd (r := dist (a.move z • a.Λ) v887503.o) dist_nonneg
      (by rw [hdist]; exact a.dist_o)
    linarith
  · rw [w333658, a.w903153, one_smul]
    obtain ⟨g, w572354, hoff⟩ := a.small x.y w387345
    have hd := fine_sym_dist h hs qp
      (w592256 g x.y x.s x.t (V.level x.s x.t x.β) hW htight hoff).1
      (w592256 (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW htight (a.w299417 x.y hxa)).1
    have hc := w637068 d a.w907786 ((w795580 (a.move x.y)).trans (w795580 g).symm)
    have hm := dist_o_pert h qp hd (r := dist a.Λ v887503.o) dist_nonneg a.dist_o
    have w399197 := (abs_le.1 ((w620020.w805959.lipschitz A d a.q a.Λ (g • a.Λ) a.w907786
      ((A.w713460 a.q g a.Λ).1.trans a.w907786)).1 (w620020.w861925 A g T₀))).1
    rw [hinv, dist_comm] at w399197
    linarith

open private w549215 w863740 w838534 from P.M98575

private theorem shifted_scale {L : Type*} [w694147 L] (c : ℝ≥0) (x : w560912 L) (u : ℝ)
    {S : L} (h : S ≤ x.step (-u)) : S ≤ (c • x).step (-(c * u)) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [w903466.v720974, w560912.w767154]
  rw [w560912.w927538 hc, neg_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hc)]
  exact h

private theorem sub_box_ind (h : ValidBase K) (Z : w536022 dep → w226370)
    (x : w036615 dep → A.M.F) (r : w036615 dep → ℕ) (N : ℕ) (u : ℝ) (hu : 0 ≤ u) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.w876224 Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (w036615 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.w876224 Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step (-u)) → S ≤ y.step (-(s.card * (N * u))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [w560912.w767154]⟩
    have hw : (G.wt (n := 2) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by funext q; simp [G.wt]
    simpa [hw] using h.rep_zero Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.w876224 Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      h.rep_mono (h.rep_nsmul (r c) (hx c))
        (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [w863740 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine h.rep_mono (h.rep_box h₁ hy hle) (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast; ring
      · ring
    · have hc := shifted_scale (r c : ℝ≥0) (x c) u (hS' c (Finset.mem_insert_self c s))
      have hs := hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb)
      have e := (le_inf hc hs).trans (w560912.w486757 _ _ _ _)
      refine e.trans (((r c : ℝ≥0) • x c ⊞₂ y).anti ?_)
      rw [Finset.card_insert_of_notMem hcs]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr c)) hu]

theorem sub_box_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (hu : 0 < u_0) (t : w036615 dep → ℝ≥0) (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.w717789 10 + 16 * (73000 * (u_0 * K.w338779)) ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.evalAtom ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.w118401
  have w194011 : Fintype.card (w536022 dep) ≤ K.Q ^ 15 := (h.card_bounds hs).2.2
  have w149162 : Fintype.card (w036615 dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at w194011; omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.w037240 20
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (w036615 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have w306891 := h.w811410 (i := 15) (j := 16) (by norm_num)
    have h21 := h.w811410 (i := 20) (j := 21) (by norm_num)
    have w147580 := h.w037240 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w755268 : (Finset.univ : Finset (w036615 dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]; nlinarith
  let r : w036615 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right w128625.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.w876224 a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.w717789 33) 100 1 := fun b =>
    h.rep_mono (V.rep_spec 0 _ (fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩)
      (Or.inl rfl)).2.2.1
      (h.radius_le 33) le_rfl le_rfl
  let Δ := 73000 * (u_0 * K.w338779)
  have hΔ : 0 ≤ Δ := mul_nonneg (by norm_num) (mul_pos hu h.w604020).le
  obtain ⟨y, hy, w424931⟩ := sub_box_ind h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N Δ hΔ (h.w978070 33).le hx hr Finset.univ w755268
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  let y' := (N : ℝ≥0)⁻¹ • y
  refine ⟨y'.v933416 (16 * Δ), ?_, fun S hS => ?_⟩
  · refine (dist_triangle _ y' _).trans (add_le_add ?_ ?_)
    swap
    · rw [dist_comm, w560912.w287306 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.mass),
        abs_of_nonneg (mul_nonneg (by norm_num) hΔ)]
    unfold y'
    have w374197 := h.rep_nsmul N
      (h.rep_mono (V.rep_spec 0 t (fun β => ⟨by simp, ht β⟩) (Or.inl rfl)).2.2.1
        (h.radius_le 33) le_rfl le_rfl)
    have w002935 :=
      (h.frame_good (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2) w194011).2.1
    have hd := (abs_sub_le_iff.1 (h.rep_metric w002935 w374197 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.w717789 10
    have w605702 : K.w014017 = (K.Q : ℝ) ^ 10 * u := by
      rw [h.w257874 (a := 10) (i := 0) rfl, w444176.w346492]
    have hsum : ∑ α : w536022 dep, (∑ j : Fin 2,
        |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
          (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (w838534 N t α)).trans ?_
      simpa using (show (Fintype.card (w536022 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast w194011)
    have h2κ : ((2 : ℕ) : ℝ) * K.level.κ ≤ K.w014017 ^ 2 :=
      h.two_kappa_le.trans (by nlinarith [sq_nonneg K.w014017])
    have hgd : w982958.w530450 K.level ((N : ℝ≥0) • G.wt dep 0 t)
        (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤ (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((w982958.w485728.2.2.2.2.2.2.1 K.level _ _).trans ?_)
        (mul_pos (h.w108856 18) (h.w978070 10)).le).2
      refine (mul_le_mul h2κ hsum (by positivity) (by positivity)).trans ?_
      rw [w605702]
      calc ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15
          = (K.Q : ℝ) ^ 35 * u ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 36 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (h.w360916 (by norm_num)) (sq_nonneg u)
        _ = ((K.Q : ℝ) ^ 18 * u) ^ 2 := by ring
    have w560937 : (N : ℝ) * K.w717789 33 = K.w717789 13 := by
      rw [hN, Nat.cast_pow]; exact h.w257874 rfl
    have hcard : (Fintype.card (w036615 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast w149162
    have w558590 : K.w717789 13 ≤ u := h.w216088 (by norm_num)
    have w239270 := mul_le_mul_of_nonneg_left w558590 (h.w108856 15).le
    have hu1 : 1 ≤ u := h.w823120 (by norm_num)
    have w643135 := mul_le_mul_of_nonneg_right
      (h.w473987 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have w147580 := mul_le_mul_of_nonneg_right
      (h.w473987 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have w075174 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.w108856 15).le hu1
    have w806489 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.w429866 15)
    have w439582 := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.w978070 13] : (0 : ℝ) ≤ K.w717789 13 + 1)
    have w068227 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [w560937] at hd; linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ w128625, w068227]
    exact hdist
  · rw [w560912.w328518, zero_sub]
    have step : S ≤ y.step (-(Fintype.card (w036615 dep) * ((N : ℝ) * Δ))) := by
      apply w424931 S
      intro b _
      have w107972 : V.evalAtom ⟨0, 0, Pi.single b 1, 0⟩ =
          (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
        change (A.act.hom (a.move 0)).app Unit _ = _
        rw [a.w903153]; exact A.act.one Unit _
      have hl : -Δ ≤ V.level 0 (Pi.single b 1) 0 := by
        simpa [Δ] using (V.level_bounds 0 (Pi.single b 1) 0).1
      exact (w107972 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)
    have e := shifted_scale (N : ℝ≥0)⁻¹ y _ step
    rw [NNReal.coe_inv, NNReal.coe_natCast, mul_left_comm, inv_mul_cancel_left₀ w128625.ne'] at e
    exact e.trans (y'.anti (neg_le_neg (mul_le_mul_of_nonneg_right
      (show (Fintype.card (w036615 dep) : ℝ) ≤ 16 by exact_mod_cast h16) hΔ)))

private theorem matrix_sum_dec (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (k w733626 ny r_x : ℝ)
    (hk₁ : (matWidth sqrt_ws : ℝ) * (u_0 * K.w338779) ≤ k)
    (hk₂ : k ≤ ((matWidth sqrt_ws + 1 : ℕ) : ℝ) * (u_0 * K.w338779))
    (hnx : w733626 ≤ 87 / 25 * K.w014017)
    (hny : ny ≤ w733626 + k)
    (hrx : r_x ≤ (sqrt_ws : ℝ) * radius_dec) :
    16 * K.w717789 11 * ny +
      normRateDec K.Q k_sym * K.w014017 * (K.w717789 33 + k * r_x + K.level.w675907) +
      K.w717789 40 + (H_supply + 2 / 10000 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 + k ^ 2 / 2 +
      (100 * K.w717789 11) * (2 * w733626 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
    (matWidth sqrt_ws : ℝ) * (k * (u_0 * K.w338779)) := by
  set wu := u_0 * K.w338779
  have hwu1 : 1 ≤ wu := qp.u0_sigma_one
  have hwu0 : 0 < wu := lt_of_lt_of_le one_pos hwu1
  have hk_244 : 244 * wu ≤ k := by
    have : (244 : ℝ) ≤ (matWidth sqrt_ws : ℝ) := by
      unfold matWidth; exact_mod_cast (Nat.le_add_left 244 (4 * sqrt_ws))
    exact (mul_le_mul_of_nonneg_right this hwu0.le).trans hk₁
  have hk0 : 0 ≤ k := by linarith
  have hwu2_k : 244 * wu ^ 2 ≤ k * wu := by
    calc 244 * wu ^ 2 = (244 * wu) * wu := by ring
      _ ≤ k * wu := mul_le_mul_of_nonneg_right hk_244 hwu0.le
  have hq_wu2 : 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 ≤ 34 * wu ^ 2 :=
    (qp.q11_L2_le_wu2 h).trans (by nlinarith [sq_nonneg wu])
  have hq_nn : 0 ≤ 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 := by
    have := h.w108856 11; positivity
  have hw11_wu := qp.w11_le_wu h
  have b1 : 16 * K.w717789 11 * ny ≤ 1904 * wu ^ 2 + k * wu := by
    have hny' : ny ≤ 87 / 25 * K.w014017 + k := by linarith
    have hp1 : 16 * K.w717789 11 * ny ≤ 16 * K.w717789 11 * (87 / 25 * K.w014017 + k) :=
      mul_le_mul_of_nonneg_left hny' (by have := h.w978070 11; positivity)
    have hp2 : 16 * K.w717789 11 * (87 / 25 * K.w014017) ≤ 1904 * wu ^ 2 := by
      have eq1 : 16 * K.w717789 11 * (87 / 25 * K.w014017) =
          (1392 / 25) * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2) := by rw [K.w057680]; ring
      rw [eq1]
      linarith [mul_le_mul_of_nonneg_left hq_wu2 (by norm_num : (0 : ℝ) ≤ 56), sq_nonneg wu]
    have hp3 : 16 * K.w717789 11 * k ≤ k * wu := by
      have : 16 * K.w717789 11 ≤ wu := by linarith [h.w978070 11]
      nlinarith
    linarith
  have b2 : normRateDec K.Q k_sym * K.w014017 * (K.w717789 33 + k * r_x + K.level.w675907) ≤
      68 * wu ^ 2 + (3 / 2 * (sqrt_ws : ℝ)) * (k * wu) := by
    have hr8 := qp.normRate_le_q8 h
    have h25 : (K.Q : ℝ) ^ 8 * K.w717789 33 = K.w717789 25 := h.w257874 rfl
    have hnr_nn : 0 ≤ normRateDec K.Q k_sym := by
      unfold normRateDec; have := h.w955518; positivity
    have p1 : normRateDec K.Q k_sym * K.w014017 * K.w717789 33 ≤ 34 * wu ^ 2 := by
      calc normRateDec K.Q k_sym * K.w014017 * K.w717789 33
          ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.w717789 33 := by
            have := h.w355061; have := h.w978070 33; gcongr
        _ = K.w717789 25 * K.w014017 := by rw [← h25]; ring
        _ ≤ K.w717789 11 * K.w014017 :=
            mul_le_mul_of_nonneg_right (h.w216088 (by decide)) h.w355061.le
        _ = 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 := by rw [K.w057680]; ring
        _ ≤ 34 * wu ^ 2 := hq_wu2
    have p2 : normRateDec K.Q k_sym * K.w014017 * (k * r_x) ≤
        (3 / 2 * (sqrt_ws : ℝ)) * (k * wu) := by
      calc normRateDec K.Q k_sym * K.w014017 * (k * r_x)
          ≤ normRateDec K.Q k_sym * K.w014017 * (k * ((sqrt_ws : ℝ) * radius_dec)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrx hk0)
              (mul_nonneg hnr_nn h.w355061.le)
        _ = (k * (sqrt_ws : ℝ)) * (normRateDec K.Q k_sym * K.w014017 * radius_dec) := by ring
        _ ≤ (k * (sqrt_ws : ℝ)) * (3 / 2 * wu) :=
            mul_le_mul_of_nonneg_left (by simpa [wu, mul_assoc] using qp.hmat_rad)
              (mul_nonneg hk0 (Nat.cast_nonneg _))
        _ = (3 / 2 * (sqrt_ws : ℝ)) * (k * wu) := by ring
    have p3 : normRateDec K.Q k_sym * K.w014017 * K.level.w675907 ≤ 34 * wu ^ 2 := by
      have htr : K.w014017 * K.level.w675907 ≤ K.w717789 33 := by
        refine le_trans ?_ (h.w216088 (by decide : 33 ≤ 60))
        rw [K.w057680, ← mul_one_div]
        exact mul_le_mul_of_nonneg_left h.trace.1 h.w355061.le
      have htr2 : K.w014017 * K.level.w675907 ≤ K.w014017 * K.w717789 33 :=
        htr.trans (le_mul_of_one_le_left (h.w978070 33).le h.w416030)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left htr2 hnr_nn).trans ?_
      simpa only [mul_assoc] using p1
    linarith
  have b3 : K.w717789 40 + (H_supply + 2 / 10000 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 +
      1 / (K.Q : ℝ) ^ 60 ≤ 170 * wu ^ 2 := by
    have p40 : K.w717789 40 ≤ 34 * wu ^ 2 := by
      calc K.w717789 40 ≤ K.w717789 11 * K.w014017 :=
            (h.w216088 (by decide : 11 ≤ 40)).trans
              (le_mul_of_one_le_right (h.w978070 11).le h.w416030)
        _ = 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 := by rw [K.w057680]; ring
        _ ≤ 34 * wu ^ 2 := hq_wu2
    have p60 : 1 / (K.Q : ℝ) ^ 60 ≤ 34 * wu ^ 2 := by
      calc 1 / (K.Q : ℝ) ^ 60 ≤ K.w717789 60 := by
            rw [K.w057680]; gcongr; exact h.w416030
        _ ≤ K.w717789 40 := h.w216088 (by decide)
        _ ≤ 34 * wu ^ 2 := p40
    have pH : (H_supply + 2 / 10000 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 ≤ 102 * wu ^ 2 := by
      calc (H_supply + 2 / 10000 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2
          ≤ (1 / (K.Q : ℝ) ^ 11 + 2 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [qp.hH_le, one_div_pos.2 (h.w108856 11),
                show 2 / 10000 / (K.Q : ℝ) ^ 11 ≤ 2 / (K.Q : ℝ) ^ 11 by gcongr; norm_num]) (sq_nonneg _)
        _ = 3 * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2) := by ring
        _ ≤ 3 * (34 * wu ^ 2) := mul_le_mul_of_nonneg_left hq_wu2 (by norm_num)
        _ = 102 * wu ^ 2 := by ring
    linarith
  have b4 : k ^ 2 / 2 ≤ (((matWidth sqrt_ws + 1 : ℕ) : ℝ) / 2) * (k * wu) := by
    have := mul_le_mul_of_nonneg_left hk₂ hk0
    linarith
  have b5 : (100 * K.w717789 11) * (2 * w733626 + k) ≤ 23664 * wu ^ 2 + k * wu := by
    have p1 : (100 * K.w717789 11) * (2 * w733626 + k) ≤
        (100 * K.w717789 11) * (174 / 25 * K.w014017 + k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := h.w978070 11; positivity)
    have p2 : (100 * K.w717789 11) * (174 / 25 * K.w014017) ≤ 23664 * wu ^ 2 := by
      have eq1 : (100 * K.w717789 11) * (174 / 25 * K.w014017) =
          696 * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2) := by rw [K.w057680]; ring
      rw [eq1]
      linarith [mul_le_mul_of_nonneg_left hq_wu2 (by norm_num : (0 : ℝ) ≤ 696), sq_nonneg wu]
    have p3 : (100 * K.w717789 11) * k ≤ k * wu := by
      have : 100 * K.w717789 11 ≤ wu := by linarith
      nlinarith
    linarith
  have h25806 : 25806 * wu ^ 2 ≤ 106 * (k * wu) := by
    linarith [mul_le_mul_of_nonneg_left hwu2_k (by norm_num : (0 : ℝ) ≤ 106), sq_nonneg wu]
  have hcoeff : (106 + 1 + 3 / 2 * (sqrt_ws : ℝ) + ((matWidth sqrt_ws + 1 : ℕ) : ℝ) / 2 + 1) *
      (k * wu) ≤ (matWidth sqrt_ws : ℝ) * (k * wu) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hk0 hwu0.le)
    unfold matWidth
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) sqrt_ws]
  have hsum_eq : 106 * (k * wu) + k * wu + (3 / 2 * (sqrt_ws : ℝ)) * (k * wu) +
      (((matWidth sqrt_ws + 1 : ℕ) : ℝ) / 2) * (k * wu) + k * wu =
      (106 + 1 + 3 / 2 * (sqrt_ws : ℝ) + ((matWidth sqrt_ws + 1 : ℕ) : ℝ) / 2 + 1) *
        (k * wu) := by ring
  linarith

theorem matrix_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (ω : ι → ℝ≥0) (p : A.X a.q) (x : w689164 (G.v995607 dep (ι → ℤ)))
    (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).w907786 p = 0)
    (w815496 : PointDec K a.q a.Λ a.frame ω p)
    (hx : x.v783589 a.w736792) (hw : w756867 x ≤ w_single) :
    w620020.w653858 d a.q p (x.eval V.evalAtom) ≤
      K.J * w530770 (w560912.v777704 (x.eval V.evalAtom)).w219048
        (V.rep 0 fun β => ω (G.w036615.v153197 β)).w219048 +
      (matWidth sqrt_ws : ℝ) * (u_0 * K.w338779) * K.J := by
  obtain ⟨-, -, hrp, -, hnx, w252782⟩ :=
    V.rep_spec 0 (fun β => ω (G.w036615.v153197 β)) (fun β => ⟨by simp, hω _⟩) (Or.inl rfl)
  simp only [lost_zero, mul_zero, add_zero] at w252782
  have hrp := h.rep_mono hrp (h.radius_le 33) le_rfl le_rfl
  have hfin := V.fin 0 (fun β => ω (G.w036615.v153197 β))
  generalize V.rep 0 (fun β => ω (G.w036615.v153197 β)) = y at hrp hnx w252782 hfin ⊢
  obtain ⟨w600426, w966369, w116069⟩ := evaluate_dec V h hs h16 hcoup qp x hx hw
  set r_x : ℝ := Real.sqrt (w756867 x) * radius_dec
  have hrx0 : 0 ≤ r_x := mul_nonneg (Real.sqrt_nonneg _) qp.hrad_pos.le
  have hrx_le : r_x ≤ (sqrt_ws : ℝ) * radius_dec :=
    mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by exact_mod_cast hw.trans qp.hw_sqrt⟩)
      qp.hrad_pos.le
  change ∀ N : ℕ, v288354.w836350 K.level a.frame
    ((N : ℝ≥0) • w560912.v777704 (x.eval V.evalAtom))
    (N * r_x) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) at w116069
  generalize x.eval V.evalAtom = T at w600426 w966369 w116069 ⊢
  have hwu0 : 0 < u_0 * K.w338779 := mul_pos qp.hu0_pos h.w604020
  have hmw_pos : (0 : ℝ) < matWidth sqrt_ws := by
    unfold matWidth; exact_mod_cast (show 0 < 4 * sqrt_ws + 244 by omega)
  set k : ℕ := ⌈(matWidth sqrt_ws : ℝ) * (u_0 * K.w338779)⌉₊
  have hk₁ : (matWidth sqrt_ws : ℝ) * (u_0 * K.w338779) ≤ (k : ℝ) := Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ ((matWidth sqrt_ws + 1 : ℕ) : ℝ) * (u_0 * K.w338779) := by
    push_cast
    linarith [Nat.ceil_lt_add_one
      (by positivity : 0 ≤ (matWidth sqrt_ws : ℝ) * (u_0 * K.w338779)), qp.u0_sigma_one]
  have hk₀ : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hk_ρ : k ≤ K.ρ := by
    refine Nat.ceil_le.2 ?_
    have hσL : K.w338779 ≤ K.w014017 := by linarith [h.w797536.2, h.w355061]
    have hu_mw : (matWidth sqrt_ws : ℝ) * u_0 ≤ 1 := by
      have hle : (matWidth sqrt_ws : ℝ) ≤ ((4 * sqrt_ws + 50000 : ℕ) : ℝ) := by
        unfold matWidth; exact_mod_cast (by omega : 4 * sqrt_ws + 244 ≤ 4 * sqrt_ws + 50000)
      exact (mul_le_mul_of_nonneg_right hle qp.hu0_pos.le).trans qp.hmat_u0
    calc (matWidth sqrt_ws : ℝ) * (u_0 * K.w338779)
        = ((matWidth sqrt_ws : ℝ) * u_0) * K.w338779 := by ring
      _ ≤ 1 * K.w014017 := mul_le_mul hu_mw hσL h.w604020.le zero_le_one
      _ = K.w014017 := one_mul _
      _ ≤ K.ρ := h.low.2.2.2
  have hQ : 1 ≤ K.Q ^ 10 := h.w037240 10
  have w800715 : K.level.w623600 y := h.w410513_low (h.rank_to410513 hrp.1 hQ)
  have hind := h.indicator_bound k w600426 w966369 hk_ρ hrp.1
  have w961789 : K.level.w623600 ((k : ℝ≥0) • w560912.v777704 T) := h.w410513_low hind.1
  obtain ⟨hdist, hb⟩ := w815496 y (h.rep_mono hrp le_rfl (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, w460165, -, -, w546358, -⟩ :=
    v288354.w819794 w776761 w464206 w982958.w485728
  have hπ : 0 ≤ K.π := h.w987722.1.le
  have hμ := h.w837146
  have w074124 := w546358 K.level a.frame y _ _ _ (K.w717789 33) (10 * K.π) K.μ
    (h.rep_forget hrp) le_rfl (by push_cast; linarith) (by simp)
  have w661166 := w546358 K.level a.frame _ _ _ _ (k * r_x) (10 * K.π)
    ((K.Q : ℝ) ^ 9 * K.μ) (w116069 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.w068945 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.w473987 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.w429866 9) hμ
    linarith [h.w456622.2.1]
  have w800729 := w546358 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (w460165 K.level a.frame y _ _ _ _ _ _ w074124 w661166 w800715 w961789) le_rfl le_rfl hm
  have htop := a.top_dec _ _ hind.2
    (add_nonneg (add_nonneg (h.w978070 33).le
      (mul_nonneg (Nat.cast_nonneg _) hrx0)) (Real.sqrt_nonneg _)) w800729
  have w942730 : k ≤ K.level.w128037 :=
    hk_ρ.trans ((Nat.le_mul_of_pos_left _ (h.w037240 60)).trans h.low.1)
  have hδ11_nn : 0 ≤ 100 * K.w717789 11 := by have := h.w978070 11; positivity
  have w108786 := w081626 d K.level.w872210.box K.level.w366885 w942730 hfin w800715.2.1
    w600426 a.w907786 hp h.w705503.le hδ11_nn hdist (hb y) htop w252782
  have hC : K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    rw [mul_one_div]; exact h.rankEntropy
  have hms := mul_le_mul_of_nonneg_left
    (matrix_sum_dec h qp k _ _ r_x hk₁ hk₂ hnx (w770684 y T k) hrx_le) h.w705503.le
  have w592256 : √(8 * (K.level.w128037 : ℝ) * K.level.η) = K.level.w675907 := rfl
  rw [w592256] at w108786
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

private theorem liouville_errors_dec (h : ValidBase K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap) :
    4 + 2 * ((matWidth sqrt_ws : ℝ) * (u_0 * K.w338779) * K.J) +
      2 * (100 * K.w717789 11 * K.J) +
      K.w717789 10 * K.J + K.J * (2 * K.w717789 33 + 1 + 2 * (K.w717789 10 + 16 * (73000 * (u_0 * K.w338779)))) +
      3241 * (u_0 * K.w338779) * K.J ≤
    (liouWidth sqrt_ws : ℝ) * u_0 * (K.w338779 * K.J) := by
  set wu := u_0 * K.w338779
  have hJ1 := h.w388164
  have hJ := h.w705503.le
  have hwu1 : 1 ≤ wu := qp.u0_sigma_one
  have h4 : 4 ≤ 4 * (wu * K.J) := by
    have : 1 ≤ wu * K.J := one_le_mul_of_one_le_of_one_le hwu1 hJ1
    linarith
  have h11 := qp.w11_le_wu h
  have h10 := qp.w10_le_wu h
  have h33 : K.w717789 33 ≤ 1 / 1000 * wu := (h.w216088 (by decide : 10 ≤ 33)).trans h10
  have hsum : (2 * (matWidth sqrt_ws : ℝ) + 3241) * wu + 2 * (100 * K.w717789 11) + K.w717789 10 +
      (2 * K.w717789 33 + 1 + 2 * (K.w717789 10 + 16 * (73000 * (u_0 * K.w338779)))) ≤ (2 * (matWidth sqrt_ws : ℝ) + 2399990) * wu := by
    linarith
  have hsumJ := mul_le_mul_of_nonneg_right hsum hJ
  have hliou : (liouWidth sqrt_ws : ℝ) * u_0 * (K.w338779 * K.J) =
      (2 * (matWidth sqrt_ws : ℝ) + 2400000) * (wu * K.J) := by
    unfold liouWidth
    dsimp only [wu]
    push_cast
    ring
  rw [hliou]
  linarith [mul_nonneg (show 0 ≤ wu by linarith) hJ]

theorem liouville_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ)
    (x x' : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (w040236 : a.HasPoint ω)
    (hω : ∀ l, ω l ≤ 1) (w732723 : ∀ l, ω l ≠ τ l → z l = 0)
    (hx : x.v783589 a.w736792) (hx' : x'.v783589 a.w736792)
    (hw : w756867 x + w756867 x' ≤ w_single)
    (w085086 : ∀ β, x.eval V.evalAtom ≤ V.evalAtom ⟨0, 0, Pi.single β 1, 0⟩)
    (w562577 : (x.eval V.evalAtom ⊔ x'.eval V.evalAtom) ⊓
      V.evalAtom ⟨0, 0, fun β => ω (G.w036615.v153197 β), γ⟩ ≤ x'.eval V.evalAtom) :
    w620020.w695190 A a.q (x.eval V.evalAtom) (x'.eval V.evalAtom) ≤
      γ * K.w338779 * K.J * w919496.rel (x.eval V.evalAtom) (x'.eval V.evalAtom) -
        a.w653858 z (x.eval V.evalAtom) - a.w653858 0 (x'.eval V.evalAtom) +
        (liouWidth sqrt_ws : ℝ) * u_0 * (K.w338779 * K.J) := by
  obtain ⟨p, w680294, w500177, w817501⟩ := w040236
  set S := x.eval V.evalAtom
  set T := x'.eval V.evalAtom
  set c : w036615 dep → ℝ≥0 := fun β => ω (G.w036615.v153197 β)
  have w513829 : 0 ≤ K.J := h.w705503.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := sub_box_dec V h hs h16 qp.hu0_pos c hc
  have hrep := h.rep_mono (V.rep_spec 0 c (fun β => ⟨zero_le, hc β⟩) (Or.inl rfl)).2.2.1
    (h.radius_le 33) le_rfl le_rfl
  set y := V.rep 0 c
  have hS : A.v968609 S := (evaluate_dec V h hs h16 hcoup qp x hx (le_of_add_le_left hw)).1
  have hT : A.v968609 T := (evaluate_dec V h hs h16 hcoup qp x' hx' (le_of_add_le_right hw)).1
  have w800715 : ∀ U, w620020.w653858 d a.q a.Λ U +
      K.J * w530770 (w560912.v777704 U).w219048 y.w219048 - 100 * K.w717789 11 * K.J ≤
      w620020.w653858 d a.q p U := by
    intro U
    have w815496 := (w500177 _ (h.rep_mono hrep le_rfl (by norm_num)
      (h.w037240 10))).2 (w560912.v777704 U)
    have hΛ := (w620020.w805959.w502595 A d a.q a.Λ a.w907786).1 U 1
    have hp := (w620020.w805959.w502595 A d a.q p w680294).1 U 1
    simp only [w620020.w680012, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (w209821 A a.q U)
      (by have := h.w978070 11; positivity : 0 ≤ 100 * K.w717789 11 * K.J)
    linarith
  have w974735 : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      w620020.w653858 d a.q p U ≤
        K.J * w530770 (w560912.v777704 U).w219048 y.w219048 +
          (matWidth sqrt_ws : ℝ) * (u_0 * K.w338779) * K.J := by
    rintro U (rfl | rfl)
    · exact matrix_dec V h hs h16 hcoup qp ω p (x ⊔ x') hω w680294 w500177 ⟨hx, hx'⟩ hw
    · exact matrix_dec V h hs h16 hcoup qp ω p (x ⊓ x') hω w680294 w500177 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.w717789 33 + 1 := by
    have w621592 := h.rep_approx (i := 99) (a.w299417 z hz) (h.rep_smul (a.move z) a.w024166.1 hrep)
    have hframe : K.w876224 a.frame (G.wt dep 0 c) (a.move z • y) (K.w717789 33) 99 1 := by
      have := (w444176.w067947 (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.w717789 33) 99 1 fun β => Or.inl zero_le).1 (by rwa [one_smul])
      rwa [one_smul] at this
    have w887369 := (h.frame_good (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
      (h.card_bounds hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.w811410 (i := 0) (j := 59) (by norm_num); rw [pow_zero] at this; omega
    have hd := h.rep_metric w887369 hframe hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have w754708 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.evalAtom ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [RepChoiceDec.evalAtom, a.w903153]; exact A.act.one Unit _
    rw [← e]; exact w562577
  have hIB := w403962.w816080.w443944 d hS hT w680294 w513829 w754708 (hsub _ w085086)
    w974735 w800715 (w817501 z hz w732723)
  obtain ⟨hr0, hr1⟩ := w227047 A a.q S T
  have w358223 : a.w653858 0 T = w620020.w653858 d a.q a.Λ T := by
    simp [PrimeLiftDec.w653858, a.w903153]
  have w658518 : a.w653858 z S = w620020.w653858 d a.q (a.move z • a.Λ) S := rfl
  have w378092 := (V.level_bounds 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * w919496.rel S T ≤
      γ * K.w338779 * K.J * w919496.rel S T + 3241 * (u_0 * K.w338779) * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w378092 w513829) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3241)
        (mul_nonneg qp.hu0_pos.le h.w604020.le)) w513829) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) w513829
  rw [w358223, w658518]
  linarith [liouville_errors_dec h qp, hIB]

private theorem lowerD_dec (a : PrimeLiftDec K dep τ k_sym k_sym_fine) (h : ValidBase K)
    (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F) (hN : 0 < N)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (hdisj : Charts.DisjWeight s t)
    (hy : K.w876224 a.frame ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 33) 10 (K.Q ^ 10)) :
    N * (K.w557612 a.w683768 (G.wt dep s t) - 60 * K.w717789 11 * K.w014017 * K.J) ≤
      d.D y := by
  have hlow := a.lower_dec N s t y hN hst hy
  have w305054 : v288354.w836350 K.level a.frame y (N * K.w717789 33) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    simpa using h.rep_forget hy
  have htop := a.top_dec y _ (h.rank_to410513 hy.1 le_rfl)
    (mul_nonneg N.cast_nonneg (h.w978070 33).le) w305054
  unfold w620020.w680012 at htop
  have w887369 := (h.frame_good (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
    (h.card_bounds hs).2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    have := h.w811410 (show 10 < 59 by norm_num)
    omega
  have w254702 := (abs_le.1 (h.rep_metric w887369 hy hy le_rfl le_rfl hc).2.2.1).2
  have hgd := wt_norm_tight h h16 N s t hst hdisj
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hgap : K.w717789 33 ≤ 1 / 100 * K.w014017 := by
    have h0 : 100 * K.w717789 33 ≤ K.w014017 := by
      simpa [K.w346492] using h.w057182 (i := 0) (j := 33) (by decide)
    linarith
  have hny : w225675 y.w219048 ≤ 87 / 25 * N * K.w014017 := by
    linarith [mul_le_mul_of_nonneg_left hgap (N.cast_nonneg (α := ℝ))]
  have hJ := h.w705503
  have a1 : 16 * K.w717789 11 * K.J * w225675 y.w219048 ≤
      56 * N * K.w717789 11 * K.w014017 * K.J := by
    have hnn : 0 ≤ N * K.w717789 11 * K.w014017 * K.J := by
      have := h.w978070 11; have := h.w355061; positivity
    calc 16 * K.w717789 11 * K.J * w225675 y.w219048
        ≤ 16 * K.w717789 11 * K.J * (87 / 25 * N * K.w014017) :=
          mul_le_mul_of_nonneg_left hny (by have := h.w978070 11; positivity)
      _ = (1392 / 25) * (N * K.w717789 11 * K.w014017 * K.J) := by ring
      _ ≤ 56 * N * K.w717789 11 * K.w014017 * K.J := by linarith
  have a2 : normRateDec K.Q k_sym * K.w014017 * K.J * (N * K.w717789 33) ≤
      N * K.w717789 11 * K.w014017 * K.J := by
    have hr8 := qp.normRate_le_q8 h
    have h25 : (K.Q : ℝ) ^ 8 * K.w717789 33 = K.w717789 25 := h.w257874 rfl
    calc normRateDec K.Q k_sym * K.w014017 * K.J * (N * K.w717789 33)
        ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J * (N * K.w717789 33) := by
          have := h.w355061; have := h.w978070 33; gcongr
      _ = N * ((K.Q : ℝ) ^ 8 * K.w717789 33) * (K.w014017 * K.J) := by ring
      _ = N * K.w717789 25 * (K.w014017 * K.J) := by rw [h25]
      _ ≤ N * K.w717789 11 * (K.w014017 * K.J) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h.w216088 (by decide)) (Nat.cast_nonneg N))
            (by have := h.w355061; positivity)
      _ = N * K.w717789 11 * K.w014017 * K.J := by ring
  have a3 : K.w717789 40 * K.J ≤ N * K.w717789 11 * K.w014017 * K.J := by
    have h1NL : 1 ≤ (N : ℝ) * K.w014017 := one_le_mul_of_one_le_of_one_le hN1 h.w416030
    calc K.w717789 40 * K.J ≤ K.w717789 11 * K.J :=
          mul_le_mul_of_nonneg_right (h.w216088 (by decide)) hJ.le
      _ ≤ K.w717789 11 * K.J * (N * K.w014017) :=
          le_mul_of_one_le_right (by have := h.w978070 11; positivity) h1NL
      _ = N * K.w717789 11 * K.w014017 * K.J := by ring
  have hzero : 0 ≤ N * K.w717789 11 * K.w014017 * K.J := by
    have := h.w978070 11; have := h.w355061; positivity
  have hterm := mul_le_mul_of_nonneg_right (lost_le_five a.depth_count.le s (fun β => (hst β).1)) hzero
  linarith only [a1, a2, a3, hzero, hterm, htop, hlow]

theorem factor_dec (V : RepChoiceDec a u_0 e_small H_supply) (hN : ValidBase K)
    (hneg : K.w291762) (hs : w554842 K dep τ) (h16 : Fintype.card (w036615 dep) ≤ 16)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : w036615 dep → ℝ≥0)
    (hz : a.v732368 z) (hl : dep l = 1) (w147078 : 0 < z l)
    (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (w298011 : g ≤ 1)
    (w721173 : ∀ β, s β = if G.w036615.v153197 β = l then 1 else 0) :
    w683092.w996999 A u (g * K.w338779) (V.evalAtom ⟨z, s, 0, b⟩)
      (V.evalAtom ⟨0, s, 0, b - g⟩) ≤
    96100 * u_0 * (K.w338779 * K.J) := by
  obtain ⟨β₀, w509319, w116099, w885853⟩ := w819358 hl
  have w168988 : ∀ β, s β = if β = β₀ then 1 else 0 := fun β => by
    by_cases hβ : β = β₀
    · subst hβ; simp [w721173, w509319]
    · have w061750 : G.w036615.v153197 β ≠ l := fun h' => hβ (w885853 β h')
      simp [w721173, hβ, w061750]
  have hst : ∀ β, s β ≤ 1 ∧ (0 : w036615 dep → ℝ≥0) β ≤ 1 := fun β =>
    ⟨by rw [w168988]; split_ifs <;> simp, by simp⟩
  have hdisj : Charts.DisjWeight s 0 := Or.inr (Or.inl rfl)
  have hw : w092124 s 0 := ⟨hst, β₀, Or.inl (by simp [w168988])⟩
  have htight : Charts.TightWeight s 0 := ⟨hdisj, β₀, Or.inl (by simp [w168988])⟩
  obtain ⟨w181829, -, hrep, hD, -, -⟩ := V.rep_spec s 0 hst hdisj
  have w425870 : w004246 (fun j : Fin 2 => G.wt dep s 0 ((β₀, false), j))
      fun j => G.wt dep s 0 ((β₀, true), j) := by
    convert w031312 hs β₀ 0 using 1 <;> funext j <;>
      simp [G.wt, w646265, w116099, w168988]
  have hsum : ∑ x, (G.wt (n := 2) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    (wt_sum16 h16 s 0 hst).trans ((by norm_num : (32 : ℝ) ≤ 100).trans
      (hN.w768790.trans ((pow_one (K.Q : ℝ)).symm.trans_le (hN.w360916 (by norm_num)))))
  have w651147 := w661388 a.frame a.w683768 0 a.w024166 (a.move z)
  have w459568 : K.w325583 (w982874 (a.move z) a.frame) a.w683768 (β₀, false) (β₀, true)
      (G.wt dep s 0) (a.move z • V.rep s 0) :=
    { w024166 := w651147
      w641148 := fun δ => (a.size δ).2
      card := (hN.card_bounds hs).2.2
      ne := by simp
      w938749 := a.w938749 β₀
      w456294 := hN.small_smul _ (V.fin s 0) w181829
      rep := hN.rep_smul _ a.w024166.1 hrep
      w903596 := w425870
      sum_le := hsum }
  obtain ⟨f, w423081, hcon⟩ := hneg _ _ _ _ _ _ w459568
  have w436055 : (z l : ℝ) ≤ Real.exp (3 * K.J) := by
    have hq : (0 : ℝ) < (a.q : ℕ) := by exact_mod_cast a.q.2.pos
    have h₁ : ((a.q : ℕ) : ℝ) ^ a.w734448 l = Real.exp (a.w734448 l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₂ := (a.w592179 l).2
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.w705503.le (hN.w429866 12)
    calc (z l : ℝ) ≤ |(z l : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.w734448 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := hz l
      _ = Real.exp (a.w734448 l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by
        rw [h₁, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg w147078.le⟩
  have w657051 : 0 < s₀ := by omega
  have w326349 : u ∣ s₀ := by rw [← hs₀] at hu; exact_mod_cast hu
  have w024330 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := by
    have : (s₀ : ℝ) = (z l : ℝ) := by exact_mod_cast hs₀
    linarith
  have w225177 : Real.log u ≤ 3 * K.J := by
    have : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd w657051 w326349
    rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_dvd_of_pos w326349 w657051)]
    linarith
  have w306636 : 0 < K.k := by have := hN.nodes.1; omega
  have w942730 : (0 : ℝ) < K.k := by exact_mod_cast w306636
  set wu := u_0 * K.w338779
  have hwu1 : 1 ≤ wu := qp.u0_sigma_one
  have hwu_pos : 0 < wu := lt_of_lt_of_le one_pos hwu1
  set L_fac : ℕ := ⌈40 * wu⌉₊
  have hC₁ : 40 * wu ≤ (L_fac : ℝ) := Nat.le_ceil _
  have hC₂ : (L_fac : ℝ) ≤ 41 * wu := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 40 * wu), hwu1]
  have w163632 : 0 < L_fac := Nat.ceil_pos.2 (by positivity)
  have hφ : 0 ≤ g * K.w338779 := mul_nonneg hg hN.w604020.le
  have w251242 : (K.k : ℝ) * (2 * K.rowRadius 33) ≤ K.k * (2 * K.rowRadius 33) := le_rfl
  have w634409 : (K.k : ℝ) * (2 * K.rowRadius 33) ≤ K.k * K.w717789 33 := by
    gcongr; unfold w444176.rowRadius; linarith only [hN.w978070 33]
  have w586426 : 2 ≤ K.Q ^ 10 := by
    have := hN.w811410 (i := 0) (j := 10) (by norm_num)
    simp only [pow_zero, mul_one] at this; omega
  have w987972 : 100 ≤ K.Q ^ 9 := by
    have := hN.w811410 (i := 0) (j := 9) (by norm_num)
    simp only [pow_zero, mul_one] at this; omega
  obtain ⟨c, hc₁, hc₂, w916902⟩ := hcon s₀ u ⌈g * K.w338779⌉₊ (K.k * L_fac)
    (K.k * V.level s 0 b - (K.k * L_fac : ℕ)) w657051 w326349 (Nat.mul_pos w306636 w163632)
  have w865293 : (K.k : ℝ) * V.level s 0 b - K.k * L_fac < c := by
    have : (K.k : ℤ) * V.level s 0 b - K.k * L_fac < c := by push_cast at hc₁; linarith
    exact_mod_cast this
  have w783691 : (c : ℝ) ≤ K.k * V.level s 0 b := by
    have : c ≤ (K.k : ℤ) * V.level s 0 b := by push_cast at hc₂; linarith
    exact_mod_cast this
  have w568169 : (V.level s 0 b : ℝ) - L_fac ≤ c / K.k := by rw [le_div_iff₀ w942730]; linarith
  have w764590 : (c : ℝ) / K.k ≤ V.level s 0 b := by rw [div_le_iff₀ w942730]; linarith
  have hw₁ := (V.level_bounds s 0 b).1
  have up₁ := (V.level_bounds s 0 b).2
  have hw₂ := (V.level_bounds s 0 (b - g)).1
  have up₂ := (V.level_bounds s 0 (b - g)).2
  have hG₁ : g * K.w338779 ≤ ⌈g * K.w338779⌉₊ := Nat.le_ceil _
  have hG₂ : (⌈g * K.w338779⌉₊ : ℝ) < g * K.w338779 + 1 := Nat.ceil_lt_add_one hφ
  have hd₁ : |(c : ℝ) / K.k - V.level s 0 b| ≤ 41 * wu := by
    rw [abs_le]; constructor <;> linarith
  have w302935 : ((c - ⌈g * K.w338779⌉₊ * K.k : ℤ) : ℝ) = c - ⌈g * K.w338779⌉₊ * K.k := by
    push_cast; ring
  have hd₂ : |((c - ⌈g * K.w338779⌉₊ * K.k : ℤ) : ℝ) / K.k - V.level s 0 (b - g)| ≤
      77000 * wu := by
    rw [w302935, sub_div, mul_div_cancel_right₀ _ w942730.ne', abs_le]
    constructor <;> linarith
  have hf₀ := w423081 0 (by rw [Nat.cast_zero]; positivity)
  simp only [Nat.cast_zero, neg_zero, w540759] at hf₀
  have w253253 : K.w876224 (G.v099498 dep z a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f 0)
      (K.k * (2 * K.rowRadius 33)) 90 2 :=
    hN.rep_mono (hN.rep_approx (i := 97) (a.w299417 z hz) hf₀) w251242 (by norm_num) le_rfl
  have w266882 := hN.rep_smul (a.move z)⁻¹ w651147.1 hf₀
  rw [w774405] at w266882
  have hHL := lowerD_dec a hN hs h16 qp K.k s 0 _ w306636 hst hdisj
    (hN.rep_mono w266882 w634409 (by norm_num) w586426)
  rw [w444176.w480140 _ hf₀.1.1] at hHL
  rw [w444176.w480140 _ (V.fin s 0)] at w916902
  have w596599 := hN.rep_approx (i := 97) (w962822 (a.w299417 z hz) _ _ 1 _) (w423081 s₀ w024330)
  rw [hs₀, w783825 a.frame z l β₀ w509319 w885853] at w596599
  have w500537 : ∀ β, s β ≤ (0 : w036615 dep → ℝ≥0) β ∨
      Function.update z l 0 (G.w036615.v153197 β) = 0 := by
    intro β
    by_cases hβ : G.w036615.v153197 β = l
    · right; simp [hβ]
    · left; simp [w721173, hβ]
  have w267843 : K.w876224 (G.v099498 dep (0 : ι → ℤ) a.frame) ((K.k : ℝ≥0) • G.wt dep s 0) (f s₀)
      (K.k * (2 * K.rowRadius 33)) 90 2 := by
    rw [w444176.w067947 a.frame (0 : ι → ℤ) s 0 _ _ _ _ _ fun _ => Or.inr rfl]
    rw [w444176.w067947 a.frame (Function.update z l 0) s 0 _ _ _ _ _ w500537] at w596599
    exact hN.rep_mono w596599 w251242 (by norm_num) le_rfl
  have ts₁ := a.step_coarse_sigma hN hs K.k 2 z s 0 (f 0) c (V.level s 0 b)
    (41 * wu) w306636 hw htight w253253 hd₁
  have ts₂ := a.step_coarse_sigma hN hs K.k 2 0 s 0 (f s₀) (c - ⌈g * K.w338779⌉₊ * K.k)
    (V.level s 0 (b - g)) (77000 * wu) w306636 hw htight w267843 hd₂
  rw [w302935] at ts₂
  have w824459 : a.v732368 0 := fun _ => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity
  have w674005 := atom_coarse V hN hs ⟨z, s, 0, b⟩ ⟨hz, hw, htight⟩
  have w389710 := atom_coarse V hN hs ⟨0, s, 0, b - g⟩ ⟨w824459, hw, htight⟩
  have dA := w674005.sym_dec hN hs ts₁ (by omega)
  have w187344 := ts₂.sym_dec hN hs w389710 (by omega)
  have hmid : w683092.w996999 A u ⌈g * K.w338779⌉₊ ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) ≤ 53 * (wu * K.J) := by
    have hX := (w683092.w574378 A u (⌈g * K.w338779⌉₊ : ℝ) ((f 0).step c)
      ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) (Nat.cast_nonneg _)).1
    have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ w942730.le) hX
    have hB := mul_le_mul_of_nonneg_left hD w942730.le
    have hq_wu2 : 1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2 ≤ 34 * wu ^ 2 :=
      (qp.q11_L2_le_wu2 hN).trans (by nlinarith [sq_nonneg wu])
    have hJ1 : K.J ≤ K.k * wu ^ 2 * K.J := by
      have : (1 : ℝ) ≤ K.k * wu ^ 2 :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast w306636)
          (by nlinarith [hwu1])
      exact le_mul_of_one_le_left hN.w705503.le this
    have hH2_wu2 : (K.k : ℝ) * ((H_supply + 60 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J) ≤
        2074 * (K.k * wu ^ 2 * K.J) := by
      have p1 : (H_supply + 60 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 ≤ 2074 * wu ^ 2 := by
        calc (H_supply + 60 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2
            ≤ (1 / (K.Q : ℝ) ^ 11 + 60 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith [qp.hH_le]) (sq_nonneg _)
          _ = 61 * (1 / (K.Q : ℝ) ^ 11 * K.w014017 ^ 2) := by ring
          _ ≤ 61 * (34 * wu ^ 2) := mul_le_mul_of_nonneg_left hq_wu2 (by norm_num)
          _ = 2074 * wu ^ 2 := by ring
      calc (K.k : ℝ) * ((H_supply + 60 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J)
          ≤ K.k * (2074 * wu ^ 2 * K.J) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p1 hN.w705503.le) w942730.le
        _ = 2074 * (K.k * wu ^ 2 * K.J) := by ring
    have eq2 : (K.k : ℝ) * (60 * K.w717789 11 * K.w014017 * K.J) +
        (K.k : ℝ) * (H_supply * K.w014017 ^ 2 * K.J) =
        (K.k : ℝ) * ((H_supply + 60 / (K.Q : ℝ) ^ 11) * K.w014017 ^ 2 * K.J) := by
      rw [K.w057680]; ring
    have h40_eq : (K.k : ℝ) * (40 * wu) * (53 * (wu * K.J)) = 2120 * (K.k * wu ^ 2 * K.J) := by
      ring
    have hwu2_nn : 0 ≤ (K.k : ℝ) * wu ^ 2 * K.J :=
      mul_nonneg (mul_nonneg w942730.le (sq_nonneg wu)) hN.w705503.le
    push_cast at w916902
    refine le_of_mul_le_mul_left ?_ (mul_pos w942730 (by positivity : 0 < 40 * wu))
    linarith
  have hmono := (w620020.w738696 A d a.q _ _ ts₁.1 ts₂.1).1 u _ _ hφ hG₁
  have w985744 : g * K.w338779 ≤ K.w338779 := mul_le_of_le_one_left hN.w604020.le w298011
  have hr₁ : 2 / 5 * (41 * wu) / K.w338779 = 82 / 5 * u_0 := by
    dsimp only [wu]; have := hN.w604020.ne'; field_simp; ring
  have hr₂ : 2 / 5 * (77000 * wu) / K.w338779 = 154000 / 5 * u_0 := by
    dsimp only [wu]; have := hN.w604020.ne'; field_simp; ring
  rw [hr₁] at dA
  rw [hr₂] at w187344
  have hq60_u0 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / 1000 * u_0 :=
    (one_div_le_one_div_of_le (hN.w108856 22) (hN.w360916 (by decide))).trans qp.hq22_u0
  have w899510 := w919496.w858848 ((f 0).step c) (V.evalAtom ⟨z, s, 0, b⟩)
  have w561995 := w919496.w858848 (V.evalAtom ⟨0, s, 0, b - g⟩)
    ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
  rw [w919496.w189959] at dA w187344
  have hrel : w919496.rel (V.evalAtom ⟨z, s, 0, b⟩) ((f 0).step c) +
      w919496.rel ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
        (V.evalAtom ⟨0, s, 0, b - g⟩) ≤ 32000 * u_0 := by
    linarith [qp.hq22_u0, qp.hu0_pos]
  have w234761 : Real.log u * (g * K.w338779) *
      (w919496.rel (V.evalAtom ⟨z, s, 0, b⟩) ((f 0).step c) +
        w919496.rel ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
          (V.evalAtom ⟨0, s, 0, b - g⟩)) ≤ 96000 * (wu * K.J) := by
    have h₁ : Real.log u * (g * K.w338779) ≤ 3 * K.J * K.w338779 :=
      mul_le_mul w225177 w985744 hφ (by have := hN.w705503; positivity)
    have h₂ := mul_le_mul h₁ hrel (add_nonneg (w919496.w858848 _ _) (w919496.w858848 _ _))
      (by have := hN.w705503; have := hN.w604020; positivity)
    have e : 3 * K.J * K.w338779 * (32000 * u_0) = 96000 * (wu * K.J) := by dsimp only [wu]; ring
    linarith
  have t₁ := w683092.w210938 A u _ (V.evalAtom ⟨z, s, 0, b⟩) ((f 0).step c)
    (V.evalAtom ⟨0, s, 0, b - g⟩) hφ
  have t₂ := w683092.w210938 A u _ ((f 0).step c)
    ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k)) (V.evalAtom ⟨0, s, 0, b - g⟩) hφ
  have l₁ := (w683092.w574378 A u _ (V.evalAtom ⟨z, s, 0, b⟩) ((f 0).step c) hφ).2
  have l₂ := (w683092.w574378 A u _ ((f s₀).step ((c : ℝ) - ⌈g * K.w338779⌉₊ * K.k))
    (V.evalAtom ⟨0, s, 0, b - g⟩) hφ).2
  have hwuJ_nn : 0 ≤ wu * K.J := mul_nonneg hwu_pos.le hN.w705503.le
  have heq8050 : 96100 * u_0 * (K.w338779 * K.J) = 96100 * (wu * K.J) := by dsimp only [wu]; ring
  linarith

theorem reduce_dec (V : RepChoiceDec a u_0 e_small H_supply) (h : ValidBase K)
    (hs : w554842 K dep τ)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (𝒲 : List (w689164 (G.v995607 dep (ι → ℤ)))) (M : ℤ) (M_bound : ℕ)
    (w264725 : ∀ x ∈ 𝒲, x.v783589 a.w736792)
    (hw : (𝒲.map w756867).sum ≤ K.Q ^ 2) (hM : M ≠ 0)
    (hMb : (M_bound : ℝ) ≤ (K.Q : ℝ) ^ 2)
    (w625586 : |(M : ℝ)| ≤ Real.exp ((M_bound : ℝ) * K.J)) :
    ∃ P ∈ K.level.w473136, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : w536022 dep → w131897 → ZMod ((P : ℕ) ^ 2), w369767 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |w919496.val (x.eval V.evalAtom) -
          w919496.val (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E)| ≤
            w756867 x * (4821 * u_0) ∧
          -((w756867 x : ℝ) * (u_0 / 500)) ≤ w919496.val (x.eval V.evalAtom) -
          w919496.val (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := w464206
  have hμ : 0 ≤ K.μ := h.w837146
  have w601594 : ∀ x ∈ 𝒲, K.level.w992336 (w756867 x * (8 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, w239044 ((P : ℕ) ^ 2) a.frame E (90 * K.π) →
        w919496.v560712 (A.red P (x.eval V.evalAtom))
          (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E) ≤
            w756867 x * (48205 / 10 * u_0 + 1 / (K.Q : ℝ) ^ 60) ∧
        w919496.v560712 (A.red P (x.eval V.evalAtom)) (x.eval fun i => V.modAtom i P E) ≤
            w756867 x * (1 / (K.Q : ℝ) ^ 22 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : w756867 x ≤ K.Q ^ 2 := (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have w004267 := h.w811410 (i := 2) (j := 9) (by norm_num)
    have w240261 : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by omega
    have w592256 := PrimeLiftDec.w122264.eval_dec h V.evalAtom
      (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779)) (48205 / 10 * u_0) 3 x
      ((w264725 x hx).mono fun i hi => atom_reduce V h hs qp i hi) w240261
    have chosen := PrimeLiftDec.w122264.eval_dec h V.evalAtom V.modAtom
      (1 / (K.Q : ℝ) ^ 22) 3 x ((w264725 x hx).mono fun i hi => atom_coarse V h hs i hi) w240261
    refine hmono K.level _ _ _ _ (hand K.level _ _ _ _ w592256.2.2 chosen.2.2)
      (le_of_eq (by push_cast; ring)) ?_
    exact fun P _ hp => ⟨hp.1.1, fun E he => ⟨hp.1.2 E he, hp.2.2 E he⟩⟩
  have w887369 := (h.frame_good (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
    (h.card_bounds hs).2.2).1
  have w713276 : K.level.w992336 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map w756867).sum : ℝ) * (8 * K.μ) + 2 * ((M_bound : ℝ) * K.J) + 1 + 0 <
      K.level.w473136.card := by
    refine h.w580372 ?_
    have h₁ : ((𝒲.map w756867).sum : ℝ) * (8 * K.μ) ≤ (K.Q : ℝ) ^ 2 * (8 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (M_bound : ℝ) * K.J ≤ K.μ :=
      (mul_le_mul_of_nonneg_right
        (hMb.trans (h.w360916 (i := 2) (j := 20) (by norm_num))) h.w705503.le).trans h.w259884
    have h₃ := h.w473987 (i := 2) (j := 60) (by norm_num)
    have hq2 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      h.w768790.trans ((pow_one (K.Q : ℝ)).symm.trans_le (h.w360916 (by norm_num)))
    have h₄ : (8 * (K.Q : ℝ) ^ 2 + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith) hμ
    linarith [h.w284973]
  obtain ⟨P, w755951, ⟨⟨w310906, w551916⟩, w158248⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (w253472 K.level w756867 (8 * K.μ) _ 𝒲 w601594)
        (hdvd K.level M ((M_bound : ℝ) * K.J) hM w625586)) w713276) w887369) hcard
  refine ⟨P, w755951, w158248, w551916.1, E, hE.1, fun x hx => ?_⟩
  have hd := (w310906 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.w987722.1])⟩
  have hq60_u0 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / 1000 * u_0 :=
    ((one_div_le_one_div_of_le (h.w108856 22) (h.w360916 (by decide))).trans qp.hq22_u0).trans
      (by linarith [qp.hu0_pos])
  have w107972 : w919496.val (A.red P (x.eval V.evalAtom)) = w919496.val (x.eval V.evalAtom) :=
    A.w884336 P _
  rw [← w107972]
  constructor
  · refine (w919496.w318761 _ _).trans (hd.1.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hq60_u0, qp.hu0_pos]) (Nat.cast_nonneg _)
  · have mono : x.eval (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E) ≤
        x.eval (fun i => V.modAtom i P E) := by
      clear hx hd w107972
      induction x with
      | atom i => exact w560912.anti _ (V.level_below i.s i.t i.β)
      | sup _ _ i j => exact sup_le_sup i j
      | inf _ _ i j => exact inf_le_inf i j
    have e1 := (abs_le.mp ((w919496.w318761 _ _).trans hd.2)).1
    have e2 := w919496.strict.monotone mono
    have e3 := mul_le_mul_of_nonneg_left
      (show 1/(K.Q:ℝ)^22+1/(K.Q:ℝ)^60 ≤ u_0/500 by linarith only [qp.hu0_pos, hq60_u0, qp.hq22_u0])
      (Nat.cast_nonneg (α := ℝ) (w756867 x))
    linarith only [e1,e2,e3]

end QueryEstimates

section SplitLatticePackaging
variable {A : v746865} {d : v622112 A}

def sendDec {T : w673368} {K : w444176 d 2} {k_sym k_sym_fine : ℕ}
    (a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) :
    Arithmetic.Atom T → G.v995607 T.dep (T.ι → ℤ) :=
  G.v995607.map (fun v : w541061.w300491 T => w374670 a.q a.w734448 y e v.1)

theorem admissible_dec {T : w673368} {K : w444176 d 2} {k_sym k_sym_fine : ℕ}
    (a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : ValidBase K) (hQ' : K.Q ^ 12 ≤ Q') (w573381 : w077423 T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.w734448 l) ∧ (∀ v, a.v732368 (w374670 a.q a.w734448 y e v)) ∧
      w374670 a.q a.w734448 y e T.o = 0 ∧
      ∀ v ∈ T.small, w874569 K a.q a.w734448 (w374670 a.q a.w734448 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have w190203 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have w970897 : (0 : ℝ) < Q' := (h.w108856 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : w439130.v023688 (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ w970897]; linarith [(w573381.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.w705503.le (h.w108856 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (w439130.v023688 (y v l)) := by
          rw [w439130.v023688, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log w190203]
  have he : ∀ v l, e v l ≤ a.w734448 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (w573381.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.w734448 l * Real.log q := (a.w592179 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.w705503.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.w734448 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [w374670, w573381.zero], fun v hs => ?_⟩
  · calc |((w374670 a.q a.w734448 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.w734448 l - e v l) := by simp [w374670, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.w734448 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.w734448 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := w573381.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [w374670, h0]⟩

theorem splitLattice_of_queries {T : w673368}
    {s : w816080} {k w_single sqrt_ws D k_sym k_sym_fine : ℕ}
    {K : w444176 d 2} {a : PrimeLiftDec K T.dep T.τ k_sym k_sym_fine}
    {u_0 e_small H_supply radius_dec ε_step C_gap : ℝ}
    {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ}
    (V : RepChoiceDec a u_0 e_small H_supply)
    (hU : ValidBase K) (hneg : K.w291762) (hs : w554842 K T.dep T.τ)
    (h16 : Fintype.card (w036615 T.dep) ≤ 16) (hcoup : CoupledFrame K)
    (qp : QueryParams K k_sym k_sym_fine w_single sqrt_ws u_0 e_small H_supply radius_dec ε_step C_gap)
    (control : Precision.Controlled T s)
    (hQ' : K.Q ^ 12 ≤ D) (adm : w077423 T D K.J a.q y e)
    (ok : ∀ r ∈ T.rules, a.HasPoint r.ω) :
    ∃ L : Charts.SplitLatticeData T s k (Arithmetic.costs T y K.J) w_single
        (85 / 100000 * u_0) (354 / 100000 * u_0) (1 / 100000 * u_0) (96100 * u_0)
        ((liouWidth sqrt_ws : ℝ) * u_0),
      ∀ x : Arithmetic.Query T,
        w919496.val (x.eval L.val) = w919496.val ((x.map (sendDec a y e)).eval V.evalAtom) := by
  obtain ⟨-, hadm, hz, smallPoint⟩ := admissible_dec a D y e hU hQ' adm
  have hc : 0 < K.w338779 * K.J := mul_pos hU.w604020 hU.w705503
  set toSite : Arithmetic.Atom T → G.v995607 T.dep (T.ι → ℤ) := sendDec a y e with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (w374670 a.q a.w734448 y e)
  have point : ∀ o, a.v732368 (pt o)
    | none => fun l => by simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]; positivity
    | some v => hadm v
  have integral : ∀ x : w689164 (Arithmetic.Atom T),
      A.v968609 (x.eval fun b => V.evalAtom (toSite b)) := by
    intro x
    induction x with
    | atom b => exact v746865.w450670 _ ((V.fin _ _).2 _)
    | sup x x' ih ih' => exact v746865.w842092 ih ih'
    | inf x x' ih ih' => exact v746865.w067405 ih ih'
  have allowed : ∀ {b}, Charts.TightAllowed T k b → a.w736792 (toSite b) :=
    fun hb => ⟨hadm _, ⟨hb.1.1, hb.1.2.1⟩, hb.2⟩
  have supported : ∀ {x : w689164 (Arithmetic.Atom T)},
      x.v783589 (Charts.TightAllowed T k) → (x.map toSite).v783589 a.w736792 :=
    fun hx => w689164.v783589.v011456 (q' := a.w736792)
      (g := fun b => w689164.atom (toSite b)) (fun _ hb => allowed hb) hx
  have atZero : ∀ s' t' β, toSite ⟨0, s', t', β⟩ = ⟨0, s', t', β⟩ := fun s' t' β => by
    simp only [hat, sendDec, G.v995607.map]
    exact congrArg (fun z => (⟨z, s', t', β⟩ : G.v995607 T.dep (T.ι → ℤ))) hz
  have nonneg : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.w338779 := fun r hr f hf =>
    mul_nonneg ((control r hr).2 f hf).2.1 hU.w604020.le
  have away : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
    fun r hr f hf hd => ((adm.w031609 r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  have hadd4 : 4 ≤ 1 / 100000 * u_0 * (K.w338779 * K.J) := by
    have : 4 ≤ 1 / 100000 * (u_0 * K.w338779) := by linarith [qp.hu0_sigma]
    calc (4 : ℝ) = 4 * 1 := by ring
      _ ≤ (1 / 100000 * (u_0 * K.w338779)) * K.J :=
          mul_le_mul this hU.w388164 zero_le_one (by linarith)
      _ = 1 / 100000 * u_0 * (K.w338779 * K.J) := by ring
  refine ⟨{
    𝔏 := A.M.Sub Unit
    val := fun b => V.evalAtom (toSite b)
    Ψ := fun o S => a.w653858 (pt o) S / (K.w338779 * K.J)
    io := fun S S' => w620020.w695190 A a.q S S' / (K.w338779 * K.J)
    w899098 := fun r f S S' =>
      w683092.w996999 A (y r.z f.ϖ).natAbs (f.g * s.N * K.w338779) S S' /
        (K.w338779 * K.J)
    w599941 := fun x x' =>
      div_nonneg (w620020.w805959.w855317 A d a.q a.Λ _ _ (integral x) (integral x')).1 hc.le
    w101339 := fun r hr f hf S S' => by
      have h1 := (w683092.w658903.1 A (y r.z f.ϖ).natAbs _ S S' (nonneg r hr f hf)).2
      rw [div_le_iff₀ hc, Arithmetic.costs, Precision.height]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.w705503.ne']
    w699220 := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (w683092.w658903.2.1 A _ _ S S' S'' (nonneg r hr f hf)) hc.le
    w315026 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right
        ((w620020.w805959.w996999 A d a.q _ _ (integral x) (integral x')).2.1 _ _ S
          (nonneg r hr f hf) (away r hr f hf)).1 hc.le
    w144267 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right
        ((w620020.w805959.w996999 A d a.q _ _ (integral x) (integral x')).2.1 _ _ S
          (nonneg r hr f hf) (away r hr f hf)).2 hc.le
    top := fun o x hx hw => by
      have h1 := upper_dec V hU hs h16 hcoup qp (pt o) (x.map toSite) (point o)
        (supported hx) (by rw [w935253]; exact hw) false (by simp)
      rw [w689164.v803917, w935253] at h1
      exact (div_le_iff₀ hc).2 h1
    top_thin := fun o x hx hw hthin => by
      have hmap : Charts.leafMass (fun i => Charts.rowCost i.s i.t) (x.map toSite) =
          Charts.leafMass (fun i => Charts.rowCost i.s i.t) x := by
        clear hx hw hthin
        induction x with
        | atom b => rfl
        | sup x y ix iy | inf x y ix iy =>
          simp only [w689164.map,w689164.v011456,Charts.leafMass,Charts.supLeaves,List.map_append,List.sum_append] at ix iy ⊢
          rw [ix,iy]
      have h1 := upper_dec V hU hs h16 hcoup qp (pt o) (x.map toSite) (point o)
        (supported hx) (by rw [w935253]; exact hw) true (fun _ => by rw [hmap,w935253]; exact hthin)
      rw [w689164.v803917, w935253] at h1
      exact (div_le_iff₀ hc).2 h1
    w853319 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (w620020.w805959.w855317 A d a.q (a.move (pt o) • a.Λ) _ _
          (integral x) (integral x')).2 hc.le
      have h4 : 4 / (K.w338779 * K.J) ≤ 1 / 100000 * u_0 := (div_le_iff₀ hc).2 hadd4
      simp only [add_div] at h1
      simp only [PrimeLiftDec.w653858]
      linarith
    w983705 := fun o b hb hf => by
      have side : (toSite b).y = pt o ∨ ((toSite b).y = 0 ∧ (toSite b).s ≤ (toSite b).t) ∨
          (pt o = 0 ∧ w874569 K a.q a.w734448 (toSite b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, smallPoint _ (hb.1.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ w300987.w226221.v414455 T b) with h1 | ⟨h0, hst⟩
          · left
            change w374670 a.q a.w734448 y e b.y.1 = _
            rw [h1]; rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change w374670 a.q a.w734448 y e b.y.1 = 0
            rw [h0]; exact hz
      have h1 := lower_dec V hU hs h16 hcoup qp (pt o) (toSite b) (point o) (allowed hb) side
      rw [le_div_iff₀ hc]
      linarith
    base_lower := by
      have he : ∀ (s' t' : w036615 T.dep → ℝ≥0) b,
          toSite ⟨0,s',t',b⟩ = ⟨0,s',t',b⟩ := fun _ _ _ => by
        change (⟨w374670 a.q a.w734448 y e T.o, _, _, _⟩ : G.v995607 T.dep (T.ι → ℤ)) = _
        rw [hz]
      simp only [G.w816080.w907786, he]
      exact base_price V hU qp.hu0_pos h16 s.A
    con := fun r hr f hf => by
      obtain ⟨depth, hg0, unitBound⟩ := (control r hr).2 f hf
      have hpos := ((adm.w031609 r hr).1 f hf).1
      have h1 := factor_dec V hU hneg hs h16 qp (w374670 a.q a.w734448 y e r.z) f.ϖ
        (y r.z f.ϖ).natAbs (f.g * s.N) (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
        (hadm r.z) depth (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 unitBound
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : toSite (G.w816080.w305471 T.dep s (0 : w541061.w300491 T) {f.ϖ} (f.g + r.θ)) =
          ⟨0, fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨w374670 a.q a.w734448 y e T.o,
          fun β => if G.w036615.v153197 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.o097893 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.v995607 T.dep (T.ι → ℤ)) = _
        rw [hz]; congr 1; ring
      rw [e1, div_le_iff₀ hc]
      exact h1
    w060706 := fun r hr x x' hx hx' _ _ hw hβ order => by
      obtain ⟨hω, -⟩ := control r hr
      have hw' : w756867 (x.map toSite) + w756867 (x'.map toSite) ≤ w_single := by
        rw [w935253, w935253]; exact hw
      have outside : ∀ l, r.ω l ≠ T.τ l → w374670 a.q a.w734448 y e r.z l = 0 := fun l hl => by
        rcases adm.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [w374670, h0, zero_mul]
      have hL := liouville_dec V hU hs h16 hcoup qp (w374670 a.q a.w734448 y e r.z) r.ω
        (r.γ * s.N) (x.map toSite) (x'.map toSite) (hadm r.z) (ok r hr) hω outside
        (supported hx) (supported hx') hw'
        (fun β => by rw [w689164.v803917, ← atZero]; exact hβ β)
        (by rw [w689164.v803917, w689164.v803917, ← atZero]; exact order)
      rw [w689164.v803917, w689164.v803917] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
        intro i j hij
        have coprime := (adm.w031609 r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 coprime i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 coprime j i j.2 i.2 h1))
      have sumBound := (w620020.w805959.w996999 A d a.q _ _ (integral x) (integral x')).2.2
        (Fin r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.w338779)
        (fun i => nonneg r hr _ (List.getElem_mem i.2))
        (fun i => away r hr _ (List.getElem_mem i.2)) hcop
      simp only [← Precision.height] at sumBound
      have key := Precision.divide (κ := Fin r.pl.length)
        (fun i => w439130.v023688 (y r.z r.pl[i].ϖ))
        (fun i => w683092.w996999 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.w338779)
          (x.eval fun b => V.evalAtom (toSite b)) (x'.eval fun b => V.evalAtom (toSite b)))
        (fun i => r.pl[i].g * s.N) hU.w604020 hU.w705503
        (R := w919496.rel (x.eval fun b => V.evalAtom (toSite b))
          (x'.eval fun b => V.evalAtom (toSite b)))
        sumBound hL (ε := (liouWidth sqrt_ws : ℝ) * u_0)
      rw [← Precision.sum_list, ← Precision.sum_list]
      simpa only [Arithmetic.costs, mul_assoc, pt, Option.elim, Function.comp_def] using key },
    fun x => congrArg w919496.val (w689164.v803917 V.evalAtom toSite x).symm⟩

end SplitLatticePackaging
end ErdosWoods.Three.Decoupled
