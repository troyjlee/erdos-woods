import Three.Residue.Amplification
import Three.Residue.Primes
import Three.Residue.BalancedRound

/-!
# Quantitative reserve for the balanced energy argument

We choose interpolation order ⌈λ · ratio/t⌉. The degree increment at
each step is at most λ³ pulse⁶ times the mesh factor. The scalar multiplying the degree in
the potential is chosen so that a single such increment is
negligible compared with its reserve.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def mesh [v080436] (s : Sc) := 200 * pulse s / slender s
/-- The angular drift is linear in the number of steps, whereas the
smooth loss accumulates quadratically in its own mesh scale. -/
def ratio (s : Sc) := 2 * 10^43 * cycles s^22
def rim [v080436] (s : Sc) := mesh s * ratio s / v594492 s
def order [v080436] (s : Sc) : ℝ := ratio s / v594492 s
def energyFee [v080436] (s : Sc) := s.lam^3 * pulse s ^ 6 * order s
def countSites (s : Sc) : ℝ := w716020 10 s.J
def chargeRate [v080436] (s : Sc) := 8 * countSites s / credit s
def cap [v080436] (s : Sc) (k : ℕ) : ℝ := 5 + (k:ℝ) * (129/(mesh s)^2)

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem slender_le : slender s ≤ 1 := by
  rw [slender,div_le_iff₀ (by norm_num : (0:ℝ) < 27 * 10^10),one_mul]
  exact (pow_le_one₀ h.epsilon.le (show accuracy s ≤ 1 by linarith only [h.tol])).trans
    (by norm_num)

theorem mesh_floor : 100 ≤ mesh s := by
  rw [mesh,le_div_iff₀ h.slender_pos]
  linarith only [h.pulse_big,h.slender_le]

theorem mesh_large : 10 ≤ mesh s := le_trans (by norm_num) h.mesh_floor

theorem mesh_pos : 0 < mesh s := by linarith only [h.mesh_large]

theorem ratio_limit : ratio s ≤ v594492 s := h.poly (by norm_num) (by decide)

theorem rim_pos : 0 < rim s := by
  have := h.mesh_pos
  have := h.pos
  have := zero_lt_one.trans_le h.cycle_one
  unfold rim ratio
  positivity

theorem rim_le : rim s ≤ mesh s := by
  rw [rim, div_le_iff₀ h.pos]
  exact mul_le_mul_of_nonneg_left h.ratio_limit h.mesh_pos.le

theorem order_pos : 0 < order s := by
  have hp := h.pos
  have hz := zero_lt_one.trans_le h.cycle_one
  unfold order ratio
  positivity

theorem order_small : order s ≤ 1 := (div_le_one h.pos).mpr h.ratio_limit

theorem order_le : order s ≤ mesh s := h.order_small.trans (by linarith only [h.mesh_large])

/-- The order need only dominate the square of the smoothing scale;
the full λ has one more power of t available. -/
theorem probe : 768 * (mesh s)^2 ≤ s.lam * order s := by
  have ht := h.pos
  have hz := zero_lt_one.trans_le h.cycle_one
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.lower h.order_pos.le)
  calc
    _ = 647212032 * 10^34 * cycles s^22 * v594492 s^50 := by
      unfold mesh slender accuracy pulse
      field_simp
      ring
    _ ≤ 10^43 * cycles s^22 * v594492 s^50 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    _ = _ := by unfold order ratio; field_simp

theorem probe_big : 100 ≤ s.lam * order s := by
  nlinarith only [h.probe, h.mesh_large]

theorem mesh_small : (mesh s)^2 ≤ s.lam := by
  rw [mesh,div_pow,div_le_iff₀ (pow_pos h.slender_pos 2)]
  linarith only [h.slender_room, sq_nonneg (pulse s)]

theorem mesh_capacity : 768 * (mesh s)^2 ≤ s.lam := by
  rw [mesh,div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos h.slender_pos 2)]
  linarith only [h.ample_room, sq_nonneg (pulse s)]

theorem mesh_high : mesh s ≤ v594492 s ^ 29 := by
  have p := h.pos
  have hz : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  calc
    _ = (918 * 10^17 * cycles s^11) * v594492 s^25 := by
      rw [mesh,slender,accuracy,pulse]
      field_simp
      ring
    _ ≤ v594492 s * v594492 s^25 :=
      mul_le_mul_of_nonneg_right (h.poly (by norm_num) (by decide)) (by positivity)
    _ ≤ _ := by rw [←pow_succ']; exact pow_le_pow_right₀ h.one (by decide)

theorem mesh_bound : mesh s ≤ s.lam :=
  (le_self_pow₀ (by linarith only [h.mesh_large]) two_ne_zero).trans h.mesh_small

theorem sites_pos : 0 < countSites s := Nat.cast_pos.mpr h.prime_pos

theorem rate_pos : 0 < chargeRate s := div_pos (mul_pos (by norm_num) h.sites_pos) h.credit_pos

theorem rate_cost : chargeRate s * energyFee s ≤ countSites s / (mesh s)^2 := by
  have hp := h.pos
  have lp := h.positive
  have np := h.sites_pos
  have mp := h.mesh_pos
  have pp := h.pulse_pos
  have hf := h.tariff_pos
  have hz := h.cycle_one
  have hzp : 0 < cycles s := by linarith
  have b : 4 * pulse s^6 * mesh s^2 * ratio s * v594492 s ≤ s.lam * tariff s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.lower hf.le)
    calc
      _ = (4 * 17^6 * 918^2 * 2 * 10^77) * cycles s^50 * v594492 s^51 := by
        unfold mesh slender accuracy pulse ratio
        field_simp
        ring
      _ ≤ (3 * 10^91) * cycles s^50 * v594492 s^51 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (by norm_num) le_rfl (by positivity) (by positivity)
      _ = _ := by unfold tariff spread friction; ring
  unfold chargeRate energyFee credit order
  field_simp
  linarith only [b]

theorem start_cost : chargeRate s * s.lam ^ 2 ≤ countSites s := by
  have b : 8 * s.lam^2 ≤ credit s :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [h.scale] : 1 ≤ s.lam)
      (show 2 ≤ 3 by decide)) (by norm_num)).trans (h.credit_mul (by linarith only [h.big]))
  have np := h.sites_pos
  unfold chargeRate
  rw [div_mul_eq_mul_div,div_le_iff₀ h.credit_pos]
  linarith only [mul_le_mul_of_nonneg_left b np.le]

theorem rate_bound {a : ℝ} (e : chargeRate s * a ≤ 8*countSites s) : a ≤ credit s := by
  apply le_of_mul_le_mul_left _ h.rate_pos
  rw [chargeRate,div_mul_cancel₀ _ h.credit_pos.ne']
  exact e

theorem rim_capacity : (mesh s)^2 ≤ depth s * rim s := by
  have hp := h.pos
  have hc := h.cycle_one
  have hc' : 0 < cycles s := zero_lt_one.trans_le hc
  have he := h.slender_pos
  have hε : 100 * mesh s * v594492 s ≤ slender s * s.lam * ratio s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.lower he.le) (by unfold ratio; positivity : 0 ≤ ratio s))
    rw [mesh,slender,accuracy,pulse,ratio]
    field_simp
    have hpow : cycles s ^ 21 ≤ cycles s ^ 22 := pow_le_pow_right₀ hc (by decide)
    have ht51 : 0 ≤ v594492 s ^ 51 := pow_nonneg hp.le 51
    nlinarith [mul_le_mul_of_nonneg_right hpow ht51, mul_nonneg (pow_nonneg hc'.le 21) ht51]
  have hm := h.mesh_pos
  rw [depth,rim,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hε hm.le]

theorem deep : 16 * pulse s * mesh s ≤ depth s := by
  rw [depth,mesh]
  have hε := h.slender_pos
  field_simp
  linarith only [h.slender_room,sq_nonneg (pulse s)]

theorem mesh_depth : mesh s ≤ depth s :=
  (le_mul_of_one_le_left h.mesh_pos.le (show 1 ≤ 16 * pulse s by
    linarith only [h.pulse_big])).trans h.deep

theorem depth_large : 100 ≤ depth s := h.mesh_floor.trans h.mesh_depth

theorem steps_max {k : ℝ} (e : 50 * slender s ^ 2 * k ≤ 10000 * pulse s ^ 2) :
    200*k ≤ (mesh s)^2 := by
  rw [mesh,div_pow,le_div_iff₀ (pow_pos h.slender_pos 2)]
  linarith only [e]

theorem cap_good {k : ℕ} (e : 50 * slender s ^ 2 * k ≤ 10000 * pulse s ^ 2) :
    cap s k ≤ 7 := by
  have b : 129 * (k:ℝ) ≤ 2 * (mesh s)^2 := by
    linarith only [h.steps_max e,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  rw [cap,←mul_div_assoc,←le_sub_iff_add_le',div_le_iff₀ (pow_pos h.mesh_pos _)]
  linarith only [b]

theorem log_sites : Real.log (8 * countSites s) ≤ 8 * pulse s := by
  have ht := h.pos
  have hj := h.size.Jpos
  have h1 : 1 ≤ s.J^10 := one_le_pow₀ (by linarith only [h.large])
  have hN : countSites s ≤ 3*s.J^10 := by
    have n0 := Finset.card_filter_le (Finset.Icc ⌈s.J^10⌉₊ ⌊2*s.J^10⌋₊) Nat.Prime
    rw [Nat.card_Icc] at n0
    have n1 : w716020 10 s.J ≤ ⌊2*s.J^10⌋₊+1 := n0.trans (Nat.sub_le _ _)
    have n := Nat.floor_le (show 0 ≤ 2*s.J^10 by positivity)
    rw [countSites]
    refine (Nat.cast_le.2 n1).trans ?_
    push_cast
    linarith only [h1,n]
  have np := h.sites_pos
  refine (Real.log_le_log (by positivity) (show 8 * countSites s ≤ 24*s.J^10 by linarith only [hN])).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat]
  have log : 34 * Real.log s.J ≤ pulse s := by
    unfold pulse cycles
    linarith only [Real.log_nonneg (h.one.trans h.size.tJ)]
  linarith only [log,h.pulse_big,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]

theorem score_bound {a : ℝ} (ha : score (mesh s) a ≤ 8 * countSites s) :
    a ≤ depth s/2 := by
  have hm := h.mesh_pos
  have v := Real.log_le_log (score_pos _ _) ha
  rw [score,Real.log_exp] at v
  have b := (div_le_iff₀ hm).mp (v.trans h.log_sites)
  exact (smooth_right _ _).trans (b.trans (by linarith only [h.deep]))

end Window
end ErdosWoods.Three.Residue
