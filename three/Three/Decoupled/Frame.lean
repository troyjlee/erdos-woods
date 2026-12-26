import P.M46515
import P.M74046

/-!
# Decoupled frame admissibility without `savingQ`

Replaces `w444176.w919035` by `ValidBase`, removing the hardcoded `2^231 ≤ K.Q`
requirement (`savingQ`) so that the ramp precision `K.Q` can be chosen around `2^205`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080

structure ValidBase {A : v746865} {d : v622112 A} {n : ℕ} (K : w444176 d n) : Prop where
  w118401 : 100 ≤ K.Q
  largeQ : 1099511627776 ≤ K.Q
  short : n ≤ 2
  w054410 : 0 < n
  w804391 : n ≤ K.Q
  w144903 : (K.Q : ℝ) ^ 60 ≤ K.J
  w212723 : (K.Q : ℝ) ^ 60 ≤ K.w014017
  w001460 : 3749 / 10000 * K.w014017 ^ 2 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 3751 / 10000 * K.w014017 ^ 2
  w598881 : 0 ≤ K.level.w199728 ∧
    (K.level.w199728 * 704 ≤ K.w717789 33 ∨
      K.level.w199728 * 792 * 256 ≤ K.w717789 22 ∧ K.Q ≤ 2^960 ∧
      ∀ P ∈ K.level.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
        (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
        w369767 (fun ω α => E α ω) →
        w560388.GaussianGap (K.level.w530544 P E a) (K.level.w515110 P E a))
  trace : K.level.w675907 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  w194281 : 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60 ∨
    (K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤ K.J / (K.Q : ℝ)^60 ∧
      2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ K.D₀)
  low : K.Q ^ 60 * K.ρ ≤ K.level.w128037 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.w710886 ∧
      K.J ≤ K.D₀ ∧
    K.w014017 ≤ K.ρ
  w456622 : 0 ≤ K.level.w068945 ∧ K.level.w068945 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  w654594 : (K.Q : ℝ) ^ 60 * K.μ < K.level.w473136.card
  w987722 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.w544112) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.w768481 - K.w544112) ≤ K.π
  w169921 : 0 ≤ K.w544112 ∧ 0 ≤ K.level.w768481 ∧
    K.w544112 + K.level.w768481 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.w544112 ≤ K.w070873 ∧ K.w070873 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  w911584 : K.w544112 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 11 + 1 → K.w070873 + i * K.w861225 ∈ K.level.sizes
  w599225 : ∀ P ∈ K.level.w473136, K.w014017 ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

namespace ValidBase
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n} (h : ValidBase K)
include h

theorem w768790 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.w118401
theorem w521076 : (1 : ℝ) ≤ K.Q := by linarith [h.w768790]
theorem w955518 : (0 : ℝ) < K.Q := by linarith [h.w768790]
theorem w553468 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.w804391
theorem w108856 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.w955518 i
theorem w429866 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.w521076
theorem w360916 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.w521076 hij
theorem w473987 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.w768790 (h.w108856 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.w360916 hij
theorem w811410 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.w473987 hij
theorem w037240 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.w429866 i
theorem w388164 : 1 ≤ K.J := (h.w429866 60).trans h.w144903
theorem w705503 : 0 < K.J := one_pos.trans_le h.w388164

theorem rankEntropy :
    K.level.w888671 * (K.level.w128037 : ℝ) * Real.log (2 * K.level.w128037) ≤
      K.J / (K.Q : ℝ) ^ 60 := by
  refine h.w194281.elim (fun bound => ?_) (fun good => good.1)
  have c0 := K.level.w872210.nonneg
  have hr : (1 : ℝ) ≤ K.level.w128037 := by exact_mod_cast K.level.w366885
  have hl : Real.log (2 * K.level.w128037) ≤ 2 * K.level.w128037 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left hl (mul_nonneg c0 (Nat.cast_nonneg _))).trans ?_
  convert bound using 1
  ring

theorem rankHeight :
    2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ K.D₀ :=
  h.w194281.elim
    (fun bound => bound.trans ((div_le_self h.w705503.le (h.w429866 60)).trans h.low.2.2.1))
    (fun good => good.2)

theorem w416030 : 1 ≤ K.w014017 := (h.w429866 60).trans h.w212723
theorem w355061 : 0 < K.w014017 := one_pos.trans_le h.w416030

theorem w402796 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.w108856 j) (h.w108856 i), mul_right_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.w473987 hij) hx |>.trans_eq' (by ring)

theorem w889977 (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.w108856 a).ne'
  have := (h.w108856 i).ne'
  rw [e, pow_add]
  field_simp

theorem w978070 (i : ℕ) : 0 < K.w717789 i := div_pos h.w355061 (h.w108856 i)
theorem w216088 {i j : ℕ} (hij : i ≤ j) : K.w717789 j ≤ K.w717789 i :=
  div_le_div_of_nonneg_left h.w355061.le (h.w108856 i) (h.w360916 hij)
theorem w057182 {i j : ℕ} (hij : i < j) : 100 * K.w717789 j ≤ K.w717789 i :=
  h.w402796 h.w355061.le hij
theorem w257874 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.w717789 j = K.w717789 i :=
  h.w889977 _ e
theorem w716782 (i : ℕ) : K.Q * K.w717789 (i + 1) = K.w717789 i := by
  simpa using h.w257874 (a := 1) (i := i) rfl
theorem w823120 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.w717789 i :=
  ((one_le_div (h.w108856 60)).2 h.w212723).trans (h.w216088 hi)

theorem radius_pos (i : ℕ) : 0 < K.rowRadius i := div_pos (h.w978070 i) (by norm_num)
theorem radius_le (i : ℕ) : K.rowRadius i ≤ K.w717789 i :=
  div_le_self (h.w978070 _).le (by norm_num)
theorem radius_high {i : ℕ} (hi : i ≤ 59) : K.w717789 60 ≤ K.rowRadius i := by
  unfold w444176.rowRadius
  rw [le_div_iff₀ (by norm_num), mul_comm]
  have hq : (512 : ℝ) ≤ K.Q := by
    exact_mod_cast (show 512 ≤ K.Q from le_trans (by decide) h.largeQ)
  exact (mul_le_mul_of_nonneg_right hq (h.w978070 60).le).trans
    ((h.w716782 59).le.trans (h.w216088 hi))
theorem radius_one {i : ℕ} (hi : i ≤ 59) : 1 ≤ K.rowRadius i :=
  (h.w823120 le_rfl).trans (h.radius_high hi)
theorem radius_mono {i j : ℕ} (hi : i ≤ j) : K.rowRadius j ≤ K.rowRadius i :=
  div_le_div_of_nonneg_right (h.w216088 hi) (by norm_num)

theorem w026634 : 0 < K.w861225 := div_pos h.w705503 (h.w108856 11)
theorem w486559 : (K.Q : ℝ) ^ 11 * K.w861225 = K.J := mul_div_cancel₀ _ (h.w108856 11).ne'
theorem w742002 : K.level.w675907 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.w108856 60)).2 (h.w429866 60))
theorem w224968 : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.w108856 60)).2 (h.w429866 60))
theorem w578368 : 0 < K.D₀ := h.w705503.trans_le h.low.2.2.1
theorem w837146 : 0 ≤ K.μ := h.w456622.1.trans h.w456622.2.1
theorem w259884 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.w108856 20).le).trans h.w456622.2.2).trans
    (mul_le_of_le_one_left h.w837146 h.w224968)
theorem w284973 : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.w429866 20) h.w388164).trans h.w259884
theorem w580372 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.w473136.card :=
  hx.trans_lt h.w654594
theorem w886673 : 1 ≤ K.ρ := by exact_mod_cast h.w416030.trans h.low.2.2.2
theorem w877700 : K.w338779 ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.w963999.trans h.w001460.2.1)
theorem w797536 : 57 / 100 * K.w014017 ≤ K.w338779 ∧ K.w338779 ≤ 64 / 100 * K.w014017 := by
  have := h.w355061
  obtain ⟨h₁, h₂, h₃⟩ := h.w001460
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem w604020 : 0 < K.w338779 := lt_of_lt_of_le (by linarith [h.w355061]) h.w797536.1

theorem cov_coarse : K.w014017 ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.w014017 ^ 2 :=
  ⟨by nlinarith [h.w001460.1, sq_nonneg K.w014017], h.w001460.2.1,
   by nlinarith [h.w001460.2.2, sq_nonneg K.w014017]⟩

theorem two_kappa_le : ((2 : ℕ) : ℝ) * K.level.κ ≤ 3751 / 5000 * K.w014017 ^ 2 := by
  have := h.w001460.2.1.trans h.w001460.2.2
  push_cast; linarith

theorem L2_le_sigma2 : K.w014017 ^ 2 ≤ 667 / 250 * K.w338779 ^ 2 := by
  rw [h.w877700]
  nlinarith [h.w001460.1, h.w001460.2.1, sq_nonneg K.w014017]

theorem L_le_sigma : K.w014017 ≤ 1633219 / 1000000 * K.w338779 := by
  refine (sq_le_sq₀ h.w355061.le (by have := h.w604020; positivity)).1 ?_
  rw [mul_pow, h.w877700]
  have := h.w001460.1.trans h.w001460.2.1
  nlinarith [sq_nonneg K.w014017]
theorem w520487 : K.w544112 + K.level.w768481 ≤ K.w861225 := by
  have h1 := h.w169921.2.2.1
  have h2 := h.w402796 h.w705503.le (show 11 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg h.w705503.le (h.w108856 60).le
  unfold w444176.w861225
  linarith

open private w211319 w064011 w554484 w998528 from P.M96521

theorem w152427 :
    K.level.w888671 * K.level.w128037 * Real.log (2 * K.level.w128037 / 1) ≤ K.D₀ := by
  rw [div_one]
  calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.rankEntropy
    _ ≤ K.J := div_le_self h.w705503.le (h.w429866 60)
    _ ≤ K.D₀ := h.low.2.2.1

theorem w150979 {y : A.M.F} {c : ℕ} (hy : w904492.w327685 y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : w904492.w327685 y K.level.w128037 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

theorem w525681 {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.w108856 i).le w288486))
    h.w578368.le

theorem w068026 {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.w578368
  gcongr
  exact h.w521076

theorem rank_low {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) (hc : c ≤ K.Q ^ 60) :
    K.level.w623600 y :=
  ⟨hy.1, h.w150979 hy.2.1 hc, hy.2.2.trans ((h.w525681 (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem rank_to410513 {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) (hc : c ≤ K.Q ^ 10) :
    K.w410513 y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc), hy.2.2.trans (h.w525681 (by exact_mod_cast hc))⟩

theorem w410513_low {y : A.M.F} (hy : K.w410513 y) : K.level.w623600 y :=
  ⟨hy.1, h.w150979 hy.2.1 (Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)),
    hy.2.2.trans ((h.w068026 (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem rank_mono {c c' : ℕ} {y : A.M.F} (hy : K.w113098 c y) (hc : c ≤ c') : K.w113098 c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.w578368.le)⟩

theorem rank_smul (g : w354531) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) :
    K.w113098 c (g • y) :=
  ⟨hy.1.v481252 g, w352097.w028290 hy.2.1 g, (d.w316874 g hy.1).trans_le hy.2.2⟩

theorem small_smul (g : w354531) {y : A.M.F} (hf : A.w152852 y) (hy : K.w077889 y) :
    K.w077889 (g • y) :=
  ⟨w352097.w028290 hy.1 g, (d.w316874 g hf).trans_le hy.2⟩

theorem w410513_smul (g : w354531) {y : A.M.F} (hy : K.w410513 y) : K.w410513 (g • y) :=
  ⟨hy.1.v481252 g, w352097.w028290 hy.2.1 g, (d.w316874 g hy.1).trans_le hy.2.2⟩

theorem rank_box {c c' : ℕ} {y y' : A.M.F} (hy : K.w113098 c y) (hy' : K.w113098 c' y')
    (hc : c + c' ≤ K.Q ^ 60) : K.w113098 (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨w971534, hI, hD⟩ := hy
  obtain ⟨w197121, hI', hD'⟩ := hy'
  have hB := w998528 K.level.w872210.box K.level.w366885 w971534 w197121
    (h.w150979 hI ((Nat.le_add_right _ _).trans hc))
    (h.w150979 hI' ((Nat.le_add_left _ _).trans hc))
  have w894435 := h.w152427
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨w971534.box w197121, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem rank_nsmul (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) :
    K.w113098 (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [w064011, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem small_ksmul {y : A.M.F} (hf : A.w152852 y) (hy : K.w077889 y) :
    K.w113098 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, w064011]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem rank_step {c : ℕ} {y : A.M.F} (hy : K.w113098 c y) (l : ℤ) :
    A.v968609 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (w554484 hy.1 hy.2.1 l).trans hy.2.2⟩

theorem indicator_bound (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.v968609 T) (w795580 : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀)
    (hN : N ≤ K.ρ) (hx : K.w113098 1 x) :
    K.w410513 ((N : ℝ≥0) • w560912.v777704 T) ∧
      K.w410513 (x ⊞₂ (N : ℝ≥0) • w560912.v777704 T) := by
  obtain ⟨fx, w930499, w252782⟩ := hx
  have w109557 := h.w578368
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  have w338389 : A.w152852 ((N : ℝ≥0) • w560912.v777704 T) := (v746865.w152852.v777704 hT).smul _
  have w593586 : w904492.w327685 ((N : ℝ≥0) • w560912.v777704 T : A.M.F) (N * 1) :=
    (w211319 T).smul N
  have w575570 : d.D ((N : ℝ≥0) • w560912.v777704 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.w108856 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [w064011, d.w086212]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have w586426 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.w811410 (i := 0) (j := 10) (by norm_num))
  have w744544 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨w338389, w593586.mono (by rw [mul_one]; exact hN.trans w744544),
    w575570.trans (h.w068026 (by norm_num))⟩, ?_⟩
  have w914496 : K.ρ ≤ K.level.w128037 :=
    (Nat.le_mul_of_pos_left _ (h.w037240 60)).trans h.low.1
  have hB := w998528 K.level.w872210.box K.level.w366885 fx w338389
    (w930499.mono (by rw [one_mul]; exact w914496))
    (w593586.mono (by rw [mul_one]; exact hN.trans w914496))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ w586426
  refine ⟨fx.box w338389, (w930499.box w593586).mono (by omega), ?_⟩
  have w894435 := h.w152427
  have w047994 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left w109557.le (one_le_mul_of_one_le_of_one_le (h.w429866 9) w288486)
  have w822706 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.w473987 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at w252782
  linarith

theorem rank_zero : K.w113098 0 0 :=
  ⟨v746865.w152852.v665726, by rw [zero_mul]; exact w904492.w327685.v665726,
    by rw [d.w379477, Nat.cast_zero, zero_mul]⟩

section Rep
variable {σ : Type} [Fintype σ] [DecidableEq σ]

open private w862573 w288858 w092577 w731038 w998335 w584752 w037477 w887519 w497044
  w750385 w301989 w548700 w590140 w518773 w443697 w660423 from P.M40161

theorem rep_mono {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.w876224 Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.w876224 Z a y e' i' c' :=
  ⟨h.rank_mono hy.1 hc, w862573 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.w987722.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.w837146)⟩

theorem rep_smul {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : w354531) (w512847 : ∀ α, Loc (Z α)) (hy : K.w876224 Z a y e i c) :
    K.w876224 (w982874 g Z) a (g • y) e i c :=
  ⟨h.rank_smul g hy.1, w288858 _ _ _ _ _ _ _ g hy.2 (w731038 K.level a).1 w512847⟩

theorem rep_approx {Z Z' : σ → w226370} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (w512847 : w587580 Z Z' K.π)
    (hy : K.w876224 Z a y e (i + 1) c) : K.w876224 Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := w092577 _ _ _ _ _ _ _ Z' K.π hy.2 w512847
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem rep_box {Z : σ → w226370} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.w876224 Z a y e i c)
    (hy' : K.w876224 Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.w876224 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have w800715 := h.rank_low hy.1 ((Nat.le_add_right c c').trans hc)
  have w130709 := h.rank_low hy'.1 ((Nat.le_add_left c' c).trans hc)
  refine ⟨h.rank_box hy.1 hy'.1 hc, w862573 _ _ _ _ _ _ _ _ _ _
    (w584752 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 w800715 w130709) ?_ le_rfl ?_⟩
  · linarith [h.w742002]
  · push_cast
    linarith [h.w456622.2.1]

theorem rep_nsmul {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.w876224 Z a y e i c) :
    K.w876224 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := w037477 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨h.rank_mono (h.rank_nsmul N hy.1) (Nat.mul_le_mul_right c N.le_succ),
    w862573 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.w837146
  push_cast
  linarith

theorem rep_ksmul {Z : σ → w226370} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.w077889 y) (hy : K.w876224 Z a y e i 1) :
    K.w876224 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := w037477 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨h.small_ksmul hy.1.1 hs, hrep⟩

theorem rep_zero (Z : σ → w226370) (i : ℕ) : K.w876224 Z 0 0 0 i 0 :=
  ⟨h.rank_zero, w660423 _ _ _ _ (by simp)⟩

theorem rep_extend {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.w876224 (Z ∘ f) b y e i c) :
    K.w876224 Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, w998335 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change w982958.w660772 K.level (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem rep_forget {Z : σ → w226370} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.w876224 Z a y e i c) :
    v288354.w836350 K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := w548700 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (w731038 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem frame_good {Z Z' : σ → w226370} {z : σ → ℝ} (g : w354531)
    (w512847 : w265253 Z z 0) (hz : ∀ α, K.w544112 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    w982958.w505523 K.level Z K.π 0 ∧ w982958.w505523 K.level Z (10 * K.π) 0 ∧
      (w587580 (w982874 g Z) Z' K.π → w982958.w505523 K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.w768481 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.w768481 - K.w544112) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.w768481 - K.w544112)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.w768481 - K.w544112) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.w768481 - K.w544112), h.w108856 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.w768481 - K.w544112) := by
        gcongr; exact h.w473987 (by norm_num)
    _ ≤ K.π := h.w987722.2.2
  have hπ := h.w987722.1
  have h₁ : w982958.w505523 K.level Z K.π 0 := w590140 (w301989 K.level Z z 0 w512847) (by linarith)
  exact ⟨h₁, w590140 h₁ (by linarith),
    fun hZ' => w590140 (w443697 (w518773 h₁ w512847.1 g) hZ') (by linarith)⟩

theorem rep_metric {Z : σ → w226370} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (w512847 : w982958.w505523 K.level Z (10 * K.π) 0)
    (hy : K.w876224 Z a y e i c) (hy' : K.w876224 Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - w982958.w530450 K.level a b| ≤ e + e' + 1 ∧
      |w530770 y.w219048 y'.w219048 -
          w982958.w028521 K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * w982958.w530450 K.level b 0 + e' * (w982958.w530450 K.level a 0 + 2 * e) + 1 ∧
      |w225675 y.w219048 - w982958.w530450 K.level a 0| ≤ e ∧ |y.v463997| ≤ e ∧
          w982958.w530450 K.level a a = 0 := by
  have hμ := h.w837146
  have w755268 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.w118401]) (by norm_num))
  have w080981 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.w068945 < K.level.w473136.card := by
    refine h.w580372 ?_
    have w652731 : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.w473987 (i := 59) (j := 60) (by norm_num)
    push_cast at w652731
    nlinarith [h.w456622.2.1, h.w429866 59]
  have w609235 : (c : ℝ) * K.μ + 0 < K.level.w473136.card := by
    nlinarith [h.w456622.1, c'.cast_nonneg (α := ℝ)]
  have w432224 : (c' : ℝ) * K.μ + 0 < K.level.w473136.card := by
    nlinarith [h.w456622.1, c.cast_nonneg (α := ℝ)]
  have w800715 := h.rank_low hy.1 ((Nat.le_add_right c c').trans w755268)
  have w130709 := h.rank_low hy'.1 ((Nat.le_add_left c' c).trans w755268)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.w987722.1.le
  have r : w982958.w660772 K.level Z a y e (10 * K.π) (c * K.μ) :=
    w862573 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : w982958.w660772 K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    w862573 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := w887519 _ _ _ _ _ _ _ _ _ _ _ _ r r' w800715 w130709 w512847 w080981
  have hI := w750385 _ _ _ _ _ _ _ _ _ _ _ _ r r' w800715 w130709 w512847 w080981
  have hN := w497044 _ _ _ _ _ _ _ _ r w512847 w609235
  have hN' := w497044 _ _ _ _ _ _ _ _ r' w512847 w432224
  have w592256 := h.w742002
  have w194377 : 0 ≤ K.level.w675907 := Real.sqrt_nonneg _
  have w681963 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : w225675 y ≤ w982958.w530450 K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
    by simp [w982958.w530450, w982958.w028521]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny w681963]

open private w559042 w967550 w541930 from P.M46515

theorem shift_frame {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ)
    {Z : σ → w226370} {z : σ → ℝ} (hs : w180949 top bot) (hB : Fintype.card B ≤ K.Q)
    (w512847 : w265253 Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.w544112) ≤ Real.exp (z (top β))) :
    ∃ g : w354531, w587580 (w982874 g Z) (w975189 (w582202 top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, w975856⟩ := w776761
  set ε := 2 * Real.exp (-K.w544112)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.w544112 + (-K.w544112 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.w544112) * Real.exp (-K.w544112 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.w544112)) *
            Real.exp (-K.w544112 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.w544112 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      w265253 (w975189 (w582202 top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [w559042] using w512847
    | insert b s hb ih =>
      rw [w541930 hs c Z hb, Finset.card_insert_of_notMem hb]
      have h' := w018676 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h'.1, h'.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := w975856 Z _ z 0 _ w512847 (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.w473987 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.w544112) := Real.exp_pos _
  nlinarith [h.w987722.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

end Rep

section RampSizes
variable {ι : Type} [Fintype ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}

open private w310542 w349137 from P.M74046

theorem card_bounds (hs : w554842 K dep τ) :
    Fintype.card (w028244 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (w480783 K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (w536022 dep) ≤ K.Q ^ 15 := by
  have h13 : K.Q ^ 11 + 3 ≤ 2 * K.Q ^ 11 := by
    have := h.w811410 (i := 0) (j := 11) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (w036615 dep) * (K.Q ^ 11 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (w036615 dep) * (K.Q ^ 11 + 3) ≤ K.Q * (2 * K.Q ^ 11) :=
          Nat.mul_le_mul hs.w345748 h13
      _ = 2 * K.Q ^ 12 := by ring
      _ ≤ 2 * K.Q ^ 14 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := h.w118401; omega) (by decide))
  have w147580 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.w118401])
      _ = K.Q ^ 15 := by ring
  have hI : Fintype.card (w028244 K dep) ≤ 2 * K.Q ^ 14 := by
    simp only [w028244, w480783, w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    nlinarith [key, Nat.zero_le (Fintype.card (w036615 dep))]
  have hY : Fintype.card (w480783 K dep) ≤ 2 * K.Q ^ 14 := by
    simp only [w028244, Fintype.card_sum] at hI
    omega
  have hN : Fintype.card (w536022 dep) ≤ 2 * K.Q ^ 14 := by
    simp only [w028244, Fintype.card_sum] at hI
    omega
  exact ⟨hI.trans w147580, hY.trans w147580, hN.trans w147580⟩

omit [Fintype ι] in
theorem size_mem (x : w028244 K dep) :
    w719274 K dep x ∈ K.level.sizes ∧ K.w544112 ≤ w719274 K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.w169921
  have w513829 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.w705503.le (h.w108856 12).le
  have w300802 : K.w544112 ≤ K.w070873 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.w911584.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.w861225 :=
      mul_nonneg (Nat.cast_nonneg _) h.w026634.le
    exact w300802.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, w300802⟩
    simpa [w719274] using h.w911584.2 0 (Nat.zero_le _)
  · exact ⟨h.w911584.1, le_rfl⟩

theorem sum_q28 (hs : w554842 K dep τ) :
    ∑ x, (w575901 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (w717301 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (w520435 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  have coord_le {o i : ℕ} (hi : i ≤ K.Q ^ 11 + 1) :
      ∑ j : Fin n, (w646265 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 11 := by
    have h1 := w310542 (n := n) o i
    have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 11 + 1 := by exact_mod_cast hi
    have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 11 := by
      simpa using h.w360916 (i := 1) (j := 11) (by norm_num)
    linarith [h.w553468, h.w429866 11]
  have mul_q28 {c : ℕ} (hc : c ≤ K.Q ^ 15) :
      (c : ℝ) * (3 * (K.Q : ℝ) ^ 11) ≤ (K.Q : ℝ) ^ 28 := by
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hc
    calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 11) ≤ (K.Q : ℝ) ^ 15 * (3 * (K.Q : ℝ) ^ 11) := by gcongr
      _ = 3 * (K.Q : ℝ) ^ 26 := by ring
      _ ≤ 3 * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_left (h.w360916 (by decide)) (by norm_num)
      _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.w768790]
      _ = (K.Q : ℝ) ^ 28 := by ring
  obtain ⟨hI, hY, hN⟩ := h.card_bounds hs
  have f1 (y : w480783 K dep) : ∑ j, (w575901 K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 11 := by
    by_cases hc : (y.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 y.1)
    · simpa only [w575901, hc, ↓reduceIte] using coord_le (Nat.succ_le_of_lt y.2.2)
    · simp [w575901, hc]
  refine ⟨(w349137 _ _ f1).trans (mul_q28 hY),
    (w349137 _ _ fun x => ?_).trans (mul_q28 hI),
    fun ω => (w349137 _ _ fun x => ?_).trans (mul_q28 hN)⟩
  · rcases x with y | ⟨β, _ | _⟩
    · exact f1 y
    · exact coord_le (Nat.zero_le _)
    · simp [w717301]
  · rcases x with ⟨β, _ | _⟩
    · simp [w520435]
    · by_cases hc : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
      · simpa only [w520435, hc, ↓reduceIte] using
          coord_le (w614258 hs (G.w036615.v153197 β)).2.1
      · simp [w520435, hc]

end RampSizes
end ValidBase
end ErdosWoods.Three.Decoupled
