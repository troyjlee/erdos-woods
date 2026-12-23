import Three.Levels.Powers

/-!
# Numerical estimates for the initial row

The large rows have distance error λ/Q^28 and mass ≤ 106 Q^22.
For mass at most 106 the same calculation gives λ/Q^51.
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

theorem space {s : ℝ} (hs : s ≤ 106 * (Q:ℝ)^22) : s ≤ 106*t^2 :=
  hs.trans (mul_le_mul_of_nonneg_left (by
    rw [show (Q:ℝ)^22 = ((Q:ℝ)^11)^2 by ring]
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

theorem error {s : ℝ} (hs : s ≤ 106 * (Q:ℝ)^22) :
    4*s/t^3 + (1+s)/t^4 ≤ 1/(Q:ℝ)^28 :=
  h.price (one_le_pow₀ h.q1) hs (by
                                     rw [mul_assoc,← pow_add]
                                     exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.q1
                                       (by decide : 22+28 ≤ 51)) (by norm_num : (0:ℝ) ≤ 512)).trans h.price_bound)

theorem small_error {s : ℝ} (hs : s ≤ 106) :
    4*s/t^3 + (1+s)/t^4 ≤ 1/(Q:ℝ)^51 := by
  apply h.price (u:=1) le_rfl (by linarith)
  rw [mul_one]
  exact h.price_bound

theorem coarse {M s : ℝ} (hsum : s ≤ 106*t^2) (hM : M ≤ 2 * ((S.lam:ℝ)^2 * J) * (106*t^2)) :
    (1 + 100 / t) * M + (1+s)*((S.lam:ℝ)^2 * J) / t^2 ≤ J ^ (34/20:ℝ) := by
  have ht := h.ht.pos
  have ht₁ := h.ht.one
  have hJ := h.ht.Jpos
  let L := (S.lam:ℝ)
  have hL : 0 ≤ L := S.lam.2
  let X := L^2 * J
  have hX : 0 ≤ X := by unfold X; positivity
  have hw : L^2 * t^3 ≤ J ^ (14/20:ℝ) := h.lam2
  have t2 : 4000 ≤ t^2 := h.huge.trans (le_self_pow₀ h.ht.one (by decide))
  have hs : 100 ≤ t := by linarith only [h.huge]
  have he : 1 + 100 / t ≤ 2 := by linarith only [(div_le_one (by positivity)).mpr hs]
  have hh : (1+s) * X / t^2 ≤ 107 * X := by
    rw [div_le_iff₀ (by positivity),mul_right_comm (107:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hsum,t2]) hX
  calc
    _ ≤ 2 * (2 * X * (106*t^2)) + 107 * X :=
      add_le_add ((mul_le_mul_of_nonneg_left hM (by positivity)).trans
        (mul_le_mul_of_nonneg_right he (by positivity))) hh
    _ = (424*t^2 + 107)*X := by ring
    _ ≤ t^3 * X := mul_le_mul_of_nonneg_right (by
      linarith only [t2,mul_le_mul_of_nonneg_right h.huge (sq_nonneg t)]) hX
    _ = (L^2*t^3) * J := by unfold X; ring
    _ ≤ J^(14/20:ℝ) * J := by gcongr
    _ = J^(34/20:ℝ) := by rw [← Real.rpow_add_one hJ.ne']; norm_num

theorem fine (hlarge : 65536 ≤ Q) {M X s : ℝ} (hs : s ≤ 106) (hX : 0 ≤ X) (hM : M ≤ 212 * X) :
    (1 + 100 / t) * M + (1+s) * X / t^2 ≤ M + X / (Q:ℝ)^9 := by
  have ht := h.ht.pos
  have hq := h.q100
  have hsq : 65536 * (Q:ℝ)^9 ≤ t := by
    have charge : (65536:ℝ) ≤ Q := by exact_mod_cast hlarge
    exact (mul_le_mul_of_nonneg_right charge (by positivity : (0:ℝ) ≤ (Q:ℝ)^9)).trans
      (by rw [← pow_succ']; exact h.qpow (by decide))
  have hpow : 65536 * (Q:ℝ)^9 ≤ t^2 :=
    hsq.trans (le_self_pow₀ h.ht.one (by decide))
  have h₁ : 100 / t * M ≤ 21200 * X / (65536 * (Q:ℝ)^9) := by
    calc
      _ ≤ 100 / (65536 * (Q:ℝ)^9) * (212*X) :=
        (mul_le_mul_of_nonneg_left hM (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      _ = _ := by ring
  have h₂ : (1+s) * X / t^2 ≤ 107 * X / (65536 * (Q:ℝ)^9) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hs] : 1+s ≤ 107) hX) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
  have hc : (21307:ℝ) ≤ 65536 := by norm_num
  have h₃ : 21307 * X / (65536 * (Q:ℝ)^9) ≤ X / (Q:ℝ)^9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 65536 * X * (Q:ℝ)^9 := by gcongr
      _ = _ := by ring
  rw [add_mul, one_mul, add_assoc]
  apply add_le_add le_rfl
  refine (add_le_add h₁ h₂).trans (le_trans (le_of_eq ?_) h₃)
  rw [← add_div]; ring

end Parameters

end ErdosWoods.Three.Levels
