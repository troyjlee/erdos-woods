import Three.Levels.Powers
import Three.Decoupled.Frame

/-!
# Frame admissibility

Adapted from P.M20073, using the new exponents for dimension, height,
and precision. The discrepancy hypothesis uses a fixed Gaussian tail margin
in the scoped build of P.M14276.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

namespace Parameters
variable {S : w361980 d 2} {J t : ℝ} {Q : ℕ} (h : Parameters S J t Q)

open w403962.w816080.w062365
open private w587685 w038936 w034372 w138563 from P.M20073

include h

theorem validBase (hlarge : 1099511627776 ≤ Q) (hD : S.w199728 * 792 * 256 ≤ (S.lam:ℝ)/(Q:ℝ)^22) :
    Decoupled.ValidBase (frame S J t Q) := by
  have w574991 := h.huge
  have w605702 := h.lam
  have w825814 := h.lam_rpow
  have w354342 := h.log_exp
  have w906024 : (20 : ℝ) ≤ J := by linarith only [h.height]
  have w632629 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have w573381 : J ^ (7/16 : ℝ) = (J ^ (1/16 : ℝ)) ^ 7 := by
    rw [← Real.rpow_mul_natCast w632629]; norm_num
  have hlev : J ^ (30/16 : ℝ) = (J ^ (1/16 : ℝ)) ^ 30 := by
    rw [← Real.rpow_mul_natCast w632629]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1/16 : ℝ)) ^ 8)⁻¹ := by
    rw [← Real.rpow_mul_natCast w632629, ← Real.rpow_neg w632629]; norm_num
  have w607588 : J = (J ^ (1/16 : ℝ)) ^ 16 := by rw [← Real.rpow_mul_natCast w632629]; norm_num
  have hw0 : 0 ≤ J ^ (1/16 : ℝ) := Real.rpow_nonneg w632629 _
  have rank_eq : (expanded S J t).w128037 = ⌊J ^ (20/40:ℝ) * t^6⌋₊ := by
    unfold expanded
    dsimp only
    rw [h.num.w128037, max_eq_right]
    exact Nat.floor_le_floor ((Real.rpow_le_rpow_of_exponent_le hJ1
      (show (1/4:ℝ) ≤ 20/40 by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.ht.one)))
  have w907243 : ((expanded S J t).w128037 : ℝ) ≤ J ^ (20/40:ℝ) * t^6 := by
    rw [rank_eq]
    exact Nat.floor_le (by positivity)
  have h30 : J ^ (20/40:ℝ)*t^6 ≤ (J ^ (1/16 : ℝ)) ^ 9 := by
    rw [pow_succ _ 8]
    exact mul_le_mul (by rw [← Real.rpow_mul_natCast w632629];norm_num) h.root (by positivity) (by positivity)
  have rank_hi := w907243.trans h30
  have rank_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) rank_hi 2
  rw [←pow_mul,show 9 * 2 = (18:ℕ) by decide] at rank_sq
  rw [w573381] at w825814
  have tw := h.root
  generalize J ^ (1/16 : ℝ) = w at w573381 h30 hlev hpi w607588 hw0 rank_hi rank_sq w825814 tw
  have hq := h.q100
  have w094685 := h.q1
  have w038255 := h.ht.one
  have w846707 := h.ht.pos.le
  have tuck {i : ℕ} (hi : i ≤ 6) : t^i ≤ w := (pow_le_pow_right₀ w038255 hi).trans tw
  have w895881 : t ≤ w := by simpa using tuck (by decide : 1 ≤ 6)
  have hw1 : 1 ≤ w := w038255.trans w895881
  have qw : (Q:ℝ)^60 ≤ w := h.q60.trans (tuck (by decide))
  have w740422 : (0 : ℝ) ≤ S.lam := S.lam.2
  have w733956 : (S.lam : ℝ) ≤ w ^ 7 :=
    w825814
  have w768266 : (Q : ℝ) ^ 60 ≤ J := w607588.symm ▸ qw.trans (le_self_pow₀ hw1 (by decide : 16 ≠ 0))
  have hc₀ : S.w888671 ≤ t ^ 2 := h.num.w888671
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have w071252 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have w404545 : t ^ 6 ≤ J := by
    rw [w607588]
    exact (tuck (by decide)).trans (le_self_pow₀ hw1 (by norm_num))
  refine
    { w118401 := h.hQ
      largeQ := hlarge
      short := le_rfl
      w054410 := by decide
      w804391 := le_trans (by decide) h.hQ
      w144903 := w768266
      w212723 := h.q60.trans ((pow_le_pow_right₀ w038255 (by decide : 6 ≤ 40)).trans w605702)
      w001460 := ?_
      w598881 := ⟨h.num.w199728.1,Or.inr ⟨hD,h.upper,h.num.coupled⟩⟩
      trace := ?_
      w194281 := ?_
      low := ?_
      w456622 := ?_
      w654594 := ?_
      w987722 := ?_
      w169921 := ?_
      w911584 := ?_
      w599225 := ?_
      nodes := ?_ }
  · exact ⟨h.num.tight.1, h.num.w001460.2.1, h.num.tight.2⟩
  ·
    change (expanded S J t).w675907 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold w361980.w675907
      change Real.sqrt (8 * ((expanded S J t).w128037 : ℝ) * S.η) ≤ _
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩

      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 23 := calc
        _ ≤ (7*(Q:ℝ)^60)^2 := by
              rw [mul_pow,← pow_mul]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (t ^ 6)^2 := pow_le_pow_left₀ (by positivity) h.seven _
        _ ≤ w^23 := by
              exact (pow_le_pow_left₀ (by positivity) (tuck (by decide : 6 ≤ 6)) 2).trans
                (pow_le_pow_right₀ hw1 (by decide))
      calc 8 * ((expanded S J t).w128037 : ℝ) * S.η ≤ 8 * w ^ 9 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 9 / (w ^ 16) ^ 2 := by rw [w607588, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 9 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 9 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 9 * w ^ 23 := by gcongr
            _ = 1 * (w ^ 16) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (w768266.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    right
    have hR : (1:ℝ) ≤ (expanded S J t).w128037 := by exact_mod_cast (expanded S J t).w366885
    have he : ((expanded S J t).w128037 : ℝ) ≤ J :=
      rank_hi.trans (by rw [w607588];exact pow_le_pow_right₀ hw1 (by decide))
    have hc : S.w888671 ≤ w := hc₀.trans (tuck (by decide))
    have hl : Real.log (2 * (expanded S J t).w128037) ≤ w^2 := by
      refine (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left he
        (by norm_num : (0:ℝ) ≤ 2))).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity)]
      nlinarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        h.ht.logJ,w895881,w574991]
    constructor
    · change S.w888671 * ((expanded S J t).w128037 : ℝ) * Real.log (2*(expanded S J t).w128037) ≤
        J / (Q:ℝ)^60
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ w * w^9 * w^2 * w := by
          have := S.w872210.nonneg
          exact mul_le_mul (mul_le_mul (mul_le_mul hc rank_hi (by positivity) hw0)
            hl (Real.log_nonneg (by linarith only [hR])) (by positivity)) qw (by positivity) (by positivity)
        _ = w^13 := by ring
        _ ≤ J := by rw [w607588];exact pow_le_pow_right₀ hw1 (by decide)
    · change 2 * S.w888671 * ((expanded S J t).w128037 : ℝ)^2 ≤ J^2
      calc
        _ ≤ w * w * w^18 := mul_le_mul (mul_le_mul (by linarith) hc S.w872210.nonneg hw0)
          rank_sq (by positivity) (by positivity)
        _ = w^20 := by ring
        _ ≤ J^2 := by rw [w607588,←pow_mul];exact pow_le_pow_right₀ hw1 (by decide)
  · change Q ^ 60 * ⌊t ^ 49⌋₊ ≤ (expanded S J t).w128037 ∧
      (Q : ℝ) ^ 60 * (⌊t ^ 49⌋₊ : ℕ) * J ^ 2 ≤ S.w710886 ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊t ^ 49⌋₊ : ℕ)
    have product : (Q : ℝ) ^ 60 * (⌊t ^ 49⌋₊ : ℝ) ≤ J^(20/40:ℝ) * t^6 := calc
      _ ≤ (Q : ℝ) ^ 60 * t ^ 49 := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
      _ ≤ J^(20/40:ℝ) * t^6 := h.capacity
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [rank_eq]
      apply Nat.le_floor
      simpa only [Nat.cast_mul,Nat.cast_pow] using product
    · rw [h.num.w710886]
      calc (Q : ℝ) ^ 60 * (⌊t ^ 49⌋₊ : ℕ) * J ^ 2 ≤ w ^ 16 * J ^ 2 :=
            mul_le_mul_of_nonneg_right ((product.trans h30).trans (pow_le_pow_right₀ hw1 (by decide))) (sq_nonneg _)
        _ = J ^ 3 := by rw [w607588]; ring
    · have hc : ((⌈t ^ 40⌉₊ : ℕ) : ℝ) ≤ t ^ 49 :=
        h.num.lam ▸ h.lam_upper.trans (pow_le_pow_right₀ w038255 (by decide))
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ (expanded S J t).w068945 ∧ (expanded S J t).w068945 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.w888671 * ((expanded S J t).w128037 : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.w888671 * ((expanded S J t).w128037 : ℝ) ^ 2 ≤ t ^ 2 * w^18 :=
            mul_le_mul hc₀ rank_sq (by positivity) (by positivity)
        _ ≤ w * w^18 := mul_le_mul_of_nonneg_right (tuck (by decide)) (by positivity)
        _ = w^19 := by ring
        _ ≤ J ^ 3 := by rw [w607588, ← pow_mul];exact pow_le_pow_right₀ hw1 (by decide)
    have w275207 : (expanded S J t).w068945 = 4 * (J ^ 3 + S.w888671 * ((expanded S J t).w128037 : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      change 4 * (S.w710886 + S.w888671 * ((expanded S J t).w128037 : ℝ) ^ 2) / S.η = _
      rw [h.num.w710886, hη]
    rw [w275207, hη, w071252]
    have w654677 : 0 ≤ S.w888671 := S.w872210.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), w071252]
      calc 4 * (J ^ 3 + S.w888671 * ((expanded S J t).w128037 : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ w094685 (by norm_num)).trans w768266).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.w473136.card
    have hcard : J ^ 9 / 2 ≤ S.w473136.card := h.num.w300989
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact w138563 w906024
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.w473136.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp ((2:ℕ) * S.w768481 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have w808409 : Real.exp (20 * -t) ≤ (w ^ 16)⁻¹ ^ 20 := by
      rw [← w607588, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have w842034 : (Q : ℝ) ^ 60 ≤ w ^ 312 :=
        qw.trans (le_self_pow₀ hw1 (by decide))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 312 * (w ^ 16)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact w587685 (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.w768481]
      exact w038936 (by push_cast; linarith only [w574991]) w846707
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.w768481 ∧ t ^ 2 + S.w768481 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ w227886 J t Q ∧
        w227886 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have w000344 : t ^ 2 + 11 * t ≤ t ^ 3 := w034372 w574991
    refine ⟨sq_nonneg t, by rw [h.num.w768481]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.w768481, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t ^ 6 := by
            gcongr; exact h.q60
        _ = t ^ 9 := by ring
        _ ≤ J := (pow_le_pow_right₀ w038255 (by decide : 9 ≤ 99)).trans h.ht.height
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t^2 := by
          refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.precision 2)
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul (by norm_num) (pow_le_pow_right₀ h.q1 (by decide))
            (by positivity) (by positivity)
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr
          _ = t ^ 4 := by ring
          _ ≤ J := (pow_le_pow_right₀ w038255 (by decide : 4 ≤ 6)).trans w404545
      unfold w227886
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 11 + 1 →
      w227886 J t Q + i * (J / (Q : ℝ) ^ 11) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P w755951
    obtain ⟨p1, p2⟩ := h.num.w110781 P w755951
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have w308795 : (S.lam : ℝ) ≤ J := by
      rw [w607588]; exact w733956.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  · change 2 ≤ 52428800 * Q ^ 66 ∧ 52428800 * Q ^ 66 * ⌊t ^ 43⌋₊ ≤ ⌊t ^ 49⌋₊ ∧
      ((52428800 * Q ^ 66 : ℕ) : ℝ) * J ^ (30/16 : ℝ) ≤ J ^ 2
    have hk := h.nodes
    refine ⟨?_, ?_, ?_⟩
    · have hq : 1 ≤ Q ^ 66 := one_le_pow₀ (by have := h.hQ; omega)
      omega
    · apply Nat.le_floor
      push_cast
      calc 52428800 * (Q : ℝ) ^ 66 * (⌊t ^ 43⌋₊ : ℝ) ≤ t^6 * t ^ 43 := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ 49 := by rw [← pow_add]
    · push_cast
      rw [hlev, w607588]
      calc 52428800 * (Q : ℝ) ^ 66 * w ^ 30 ≤ w ^ 2 * w ^ 30 := by
            gcongr
            exact hk.trans ((tuck (by decide)).trans (le_self_pow₀ hw1 (by decide)))
        _ = (w ^ 16) ^ 2 := by ring

end Parameters

/-- Recover the original admissibility statement at the coarser cutoff. -/
theorem withSaving {K : w444176 d 2} (h : Decoupled.ValidBase K)
    (big : 2^228 ≤ K.Q) : K.w919035 :=
  ⟨h.w118401, h.largeQ, big, h.short, h.w054410, h.w804391, h.w144903, h.w212723,
    h.cov_coarse, h.w598881, h.trace, h.w194281, h.low, h.w456622, h.w654594,
    h.w987722, h.w169921, h.w911584, h.w599225, h.nodes⟩

end ErdosWoods.Three.Levels
