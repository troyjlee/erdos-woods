import Three.Levels.Powers

/-!
# Numerical estimates for the initial row

For total weight s ≤ 106 Q^26 the representation error is at most
λ/Q^60. A separate estimate for s ≤ 106 gives the smaller height bill.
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

theorem space {s : ℝ} (hs : s ≤ 106 * (Q:ℝ)^26) : s ≤ t := by
  have h₂ : 106 ≤ (Q:ℝ)^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.q100 2)
  calc
    s ≤ 106 * (Q:ℝ)^26 := hs
    _ ≤ (Q:ℝ)^2 * (Q:ℝ)^26 := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ t := by rw [← pow_add]; exact h.qpow (by decide)

theorem error {s : ℝ} (hs : s ≤ 106 * (Q:ℝ)^26) :
    4*s/t^3 + (1+s)/t^4 ≤ 1/(Q:ℝ)^60 := by
  have ht := h.ht.pos
  have hq := h.q100
  have h₁ : 1 ≤ (Q:ℝ)^26 := one_le_pow₀ h.q1
  have h₂ : 2 ≤ t := by linarith only [h.huge]
  have htail : (1+s)/t ≤ 88 * (Q:ℝ)^26 := by
    rw [div_le_iff₀ ht]
    calc
      _ ≤ 88 * (Q:ℝ)^26 * 2 := by linarith only [hs,h₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  rw [pow_succ' t 3, ← div_div]
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 512 * (Q:ℝ)^26 * (Q:ℝ)^60 :=
      mul_le_mul_of_nonneg_right (by linarith only [hs,htail]) (by positivity)
    _ ≤ _ := by rw [mul_assoc, ← pow_add]; exact h.prec

theorem coarse {M : ℝ} (hM : M ≤ 2 * ((S.lam:ℝ)^2 * J) * t) :
    (1 + 3 / √t) * M + (S.lam:ℝ)^2 * J / t^13 ≤ J ^ (3/2:ℝ) := by
  have ht := h.ht.pos
  have ht₁ := h.ht.one
  have hJ := h.ht.Jpos
  have hJ₁ := ht₁.trans h.ht.tJ
  let L := (S.lam:ℝ)
  have hL : 0 ≤ L := S.lam.2
  let X := L^2 * J
  have hX : 0 ≤ X := by unfold X; positivity
  have hw : L * t ≤ J ^ (1/5:ℝ) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ ht₁ (by decide : 29 ≠ 0)) hL).trans h.lam_rpow
  have hs : 3 ≤ √t := Real.le_sqrt_of_sq_le (by linarith only [h.huge])
  have he : 1 + 3 / √t ≤ 2 := by linarith only [(div_le_one (by positivity)).mpr hs]
  calc
    _ ≤ 2 * (2 * X * t) + X :=
      add_le_add ((mul_le_mul_of_nonneg_left hM (by positivity)).trans
        (mul_le_mul_of_nonneg_right he (by positivity))) (div_le_self hX (one_le_pow₀ ht₁))
    _ = (4*t+1)*X := by ring
    _ ≤ t^2 * X := mul_le_mul_of_nonneg_right (by nlinarith only [h.huge]) hX
    _ = (L*t)^2 * J := by unfold X; ring
    _ ≤ (J^(1/5:ℝ))^2 * J := by gcongr
    _ = J^(7/5:ℝ) := by rw [← Real.rpow_mul_natCast hJ.le, ← Real.rpow_add_one hJ.ne']; norm_num
    _ ≤ J^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num)

theorem fine {M X : ℝ} (hX : 0 ≤ X) (hM : M ≤ 212 * X) :
    (1 + 3 / √t) * M + X / t^13 ≤ M + X / (Q:ℝ)^9 := by
  have ht := h.ht.pos
  have hq := h.q100
  have hsq : (Q:ℝ)^14 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.qpow le_rfl)
  have hpow : (Q:ℝ)^14 ≤ t^13 :=
    (h.qpow (by decide)).trans (le_self_pow₀ h.ht.one (by decide))
  have h₁ : 3 / √t * M ≤ 636 * X / (Q:ℝ)^14 := by
    calc
      _ ≤ 3 / (Q:ℝ)^14 * (212*X) :=
        (mul_le_mul_of_nonneg_left hM (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      _ = _ := by ring
  have h₂ : X / t^13 ≤ X / (Q:ℝ)^14 := div_le_div_of_nonneg_left hX (by positivity) hpow
  have hc : 637 ≤ (Q:ℝ)^5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq _)
  have h₃ : 637 * X / (Q:ℝ)^14 ≤ X / (Q:ℝ)^9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (Q:ℝ)^5 * X * (Q:ℝ)^9 := by gcongr
      _ = _ := by ring
  rw [add_mul, one_mul, add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add h₁ h₂).trans (le_trans (le_of_eq ?_) h₃)
  rw [← add_div]; ring

end Parameters

end ErdosWoods.Three.Levels
