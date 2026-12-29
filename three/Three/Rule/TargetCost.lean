import Three.Rule.SmallSites

/-! # Logarithmic height and denominator cost at the rational target -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}

open ErdosWoods.Three.Grouped (level)

theorem fits_num (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) (i : Axis) :
    ∃ n : ℕ, num a q i = n ∧ n ≤ q^(116 + den a q i) := by
  have more (m : ℕ) : q^m ≤ q^(116+m) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  cases i with
  | x i => exact ⟨_,rfl,(Grouped.raw_fits a hq (Grouped.face i)).trans (more _)⟩
  | z i => exact ⟨_,rfl,(Grouped.raw_fits a hq (Grouped.back i)).trans (more _)⟩
  | s => exact ⟨1,by simp [num],one_le_pow₀ hq.le⟩
  | y =>
    have yy : N ≤ N*q^43 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    exact ⟨N,rfl,(yy.trans (Grouped.lower_level hq N)).trans (more _)⟩
  | T => exact ⟨_,rfl,(Grouped.t_fit a hq hn).le.trans (more _)⟩
  | V => exact ⟨_,rfl,by rw [pow_add];exact Grouped.v_fit a hq⟩
  | W => exact ⟨_,rfl,(a.repeated_bounds hq).1.trans (more _)⟩

theorem num_cost (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) (i : Axis) :
    v023688 (num a q i) - den a q i * log q ≤ 116*log q := by
  obtain ⟨n,h,hn⟩ := fits_num a hn hq i
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have le : (n:ℝ) ≤ (q:ℝ)^(116+den a q i) := by exact_mod_cast hn
  have lg := log_le_log (by positivity) (max_le (one_le_pow₀ hq'.le) le)
  rw [log_pow] at lg
  rw [h,v023688,Int.cast_natCast,abs_of_nonneg (by positivity)]
  push_cast at lg
  linarith only [lg]

theorem capped (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) (i : Axis) :
    den a q i ≤ 3*(43*level q N) := by
  cases i with
  | x i => exact Grouped.exponent_cap a hq hn (Grouped.face i) (Grouped.face_one i)
  | z i => exact Grouped.exponent_cap a hq hn (Grouped.back i) (Grouped.back_one i)
  | W | T => exact a.mass_le hq hn
  | _ => simp only [den];omega

theorem s_log (hn : 2 ≤ N) (hq : 1 < q) :
    43 * level q N * log q ≤ log N + 86 * log q := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have z : (q:ℝ)^(43*level q N) ≤ N * (q:ℝ)^86 := by
    exact_mod_cast Grouped.upper_level hq (by omega : 0 < N)
  have h := log_le_log (by positivity) z
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at h
  push_cast at h
  exact h

theorem den_cost (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) (i : Axis) :
    den a q i * log q ≤ 3*log N + 258*log q := by
  have h : (den a q i : ℝ) ≤ 3*(43*(level q N:ℝ)) := by
    exact_mod_cast capped a hn hq i
  have le := mul_le_mul_of_nonneg_right h (log_pos (by exact_mod_cast hq : (1:ℝ) < q)).le
  linarith only [le,s_log hn hq]

theorem fits_weight (a : Data N) (hn : 2 ≤ N) (high : cutoff ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10) (i : Axis) :
    den a q i * log q ≤ ((coeff i:ℝ) - 1/scale) * (7*log N) := by
  have h := loss high hq qt
  have hp := cutoff_large.trans high
  have t := mul_le_mul_of_nonneg_right tiny (by linarith only [hp] : 0 ≤ log N)
  have hy := s_log hn hq
  have b := den_cost a hn hq i
  change _ ≤ (heights i - 1/scale) * _
  cases i <;> simp only [heights,scaled,den] at b ⊢ <;> push_cast at b ⊢ <;>
    linarith only [h,hp,t,hy,b]

#print axioms fits_weight
#print axioms num_cost
end ErdosWoods.Three.Rule
