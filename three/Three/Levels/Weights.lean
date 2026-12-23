import Three.Levels.Powers

/-!
# Numerical estimates for the initial row

The large rows have distance error λ/Q^40 and mass ≤ 106 Q^26.
For mass at most 106 the same calculation gives λ/Q^60.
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


include h

theorem space {s : ℝ} (hs : s ≤ 106 * (Q:ℝ)^26) : s ≤ 106*t^2 :=
  hs.trans (mul_le_mul_of_nonneg_left (by
    rw [show (Q:ℝ)^26 = ((Q:ℝ)^13)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (h.qpow (by decide)) _) (by norm_num))

theorem full {s : ℝ} (hs : s ≤ 106*t^2) : s ≤ t^3 := by
  refine hs.trans ?_
  rw [pow_succ' t 2]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.huge]) (sq_nonneg _)

theorem price {u s : ℝ} {p : ℕ} (h₁ : 1 ≤ u) (hs : s ≤ 106*u)
    (hpay : 512 * u * (Q:ℝ)^p ≤ t^3) :
    4*s/t^3 + (1+s)/t^4 ≤ 1/(Q:ℝ)^p := by
  have ht := h.ht.pos
  have hq := h.q100
  have h₂ : 2 ≤ t := by linarith only [h.huge]
  have htail : (1+s)/t ≤ 88 * u := by
    rw [div_le_iff₀ ht]
    calc
      _ ≤ 88 * u * 2 := by linarith only [hs,h₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by linarith only [h₁])
  rw [pow_succ' t 3, ← div_div, ← add_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hs,htail] :
    4*s+(1+s)/t ≤ 512*u) (by positivity)).trans hpay

theorem error {s : ℝ} (hs : s ≤ 106 * (Q:ℝ)^26) :
    4*s/t^3 + (1+s)/t^4 ≤ 1/(Q:ℝ)^40 :=
  h.price (one_le_pow₀ h.q1) hs (by rw [mul_assoc,← pow_add];exact h.prec)

theorem small_error {s : ℝ} (hs : s ≤ 106) :
    4*s/t^3 + (1+s)/t^4 ≤ 1/(Q:ℝ)^60 := by
  apply h.price (u:=1) le_rfl (by linarith)
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.q1 (by decide : 60 ≤ 66))
    (by norm_num : (0:ℝ) ≤ 512)).trans h.prec

theorem coarse {M : ℝ} (hM : M ≤ 2 * ((S.lam:ℝ)^2 * J) * (106*t^2)) :
    (1 + 3 / √t) * M + (S.lam:ℝ)^2 * J / t^13 ≤ J ^ (3/2:ℝ) := by
  have ht := h.ht.pos
  have ht₁ := h.ht.one
  have hJ := h.ht.Jpos
  let L := (S.lam:ℝ)
  have hL : 0 ≤ L := S.lam.2
  let X := L^2 * J
  have hX : 0 ≤ X := by unfold X; positivity
  have hw : L * t^2 ≤ J ^ (1/4:ℝ) := h.lam2
  have t2 : 4000 ≤ t^2 := h.huge.trans (le_self_pow₀ h.ht.one (by decide))
  have hs : 3 ≤ √t := Real.le_sqrt_of_sq_le (by linarith only [h.huge])
  have he : 1 + 3 / √t ≤ 2 := by linarith only [(div_le_one (by positivity)).mpr hs]
  calc
    _ ≤ 2 * (2 * X * (106*t^2)) + X :=
      add_le_add ((mul_le_mul_of_nonneg_left hM (by positivity)).trans
        (mul_le_mul_of_nonneg_right he (by positivity))) (div_le_self hX (one_le_pow₀ ht₁))
    _ = (424*t^2+1)*X := by ring
    _ ≤ t^4 * X := mul_le_mul_of_nonneg_right (by
      rw [show t^4 = (t^2)^2 by ring]; nlinarith only [t2]) hX
    _ = (L*t^2)^2 * J := by unfold X; ring
    _ ≤ (J^(1/4:ℝ))^2 * J := by gcongr
    _ = J^(3/2:ℝ) := by rw [← Real.rpow_mul_natCast hJ.le, ← Real.rpow_add_one hJ.ne']; norm_num

theorem fine {M X : ℝ} (hX : 0 ≤ X) (hM : M ≤ 212 * X) :
    (1 + 3 / √t) * M + X / t^13 ≤ M + X / (Q:ℝ)^9 := by
  have ht := h.ht.pos
  have hq := h.q100
  have hsq : (Q:ℝ)^11 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.qpow (by decide))
  have hpow : (Q:ℝ)^11 ≤ t^13 :=
    (h.qpow (by decide)).trans (le_self_pow₀ h.ht.one (by decide))
  have h₁ : 3 / √t * M ≤ 636 * X / (Q:ℝ)^11 := by
    calc
      _ ≤ 3 / (Q:ℝ)^11 * (212*X) :=
        (mul_le_mul_of_nonneg_left hM (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      _ = _ := by ring
  have h₂ : X / t^13 ≤ X / (Q:ℝ)^11 := div_le_div_of_nonneg_left hX (by positivity) hpow
  have hc : 637 ≤ (Q:ℝ)^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq _)
  have h₃ : 637 * X / (Q:ℝ)^11 ≤ X / (Q:ℝ)^9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (Q:ℝ)^2 * X * (Q:ℝ)^9 := by gcongr
      _ = _ := by ring
  rw [add_mul, one_mul, add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add h₁ h₂).trans (le_trans (le_of_eq ?_) h₃)
  rw [← add_div]; ring

end Parameters

end ErdosWoods.Three.Levels
