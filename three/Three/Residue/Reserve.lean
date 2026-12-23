import Three.Residue.Amplification
import Three.Residue.Primes
import Three.Residue.BalancedRound

/-!
# Quantitative reserve for the balanced energy argument

We choose interpolation order ⌈λ · 200 · pulse/ε⌉. The degree increment at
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
def ratio (s : Sc) := 10^46 * cycles s^22
def rim [v080436] (s : Sc) := mesh s * ratio s / v594492 s
def order [v080436] (s : Sc) := 4*rim s/v594492 s
def energyFee [v080436] (s : Sc) := s.lam^3 * pulse s ^ 6 * order s
def countSites (s : Sc) : ℝ := w716020 10 s.J
def chargeRate [v080436] (s : Sc) := 8 * countSites s / credit s
def cap [v080436] (s : Sc) (k : ℕ) : ℝ := 5 + (k:ℝ) * (129/(mesh s)^2)

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem slender_le : slender s ≤ 1 := by
  rw [slender,div_le_iff₀ (by norm_num : (0:ℝ) < 10^12),one_mul]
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

theorem order_one : 1 ≤ order s := by
  have ht := h.pos
  have hz := h.cycle_one
  have z : 0 < cycles s := by linarith only [hz]
  unfold order rim ratio mesh slender accuracy pulse
  field_simp
  linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=33) hz) (one_le_pow₀ (n:=23) h.one)]

theorem order_pos : 0 < order s := one_pos.trans_le h.order_one

theorem order_le : order s ≤ mesh s := by
  refine le_trans ?_ h.rim_le
  rw [order, div_le_iff₀ h.pos, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h.big]) h.rim_pos.le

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
    _ = (2*10^21 * cycles s^11) * v594492 s^25 := by
      rw [mesh,slender,accuracy,pulse]
      field_simp
      ring
    _ ≤ v594492 s * v594492 s^25 := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.size.window) (by positivity)
      change 2*10^21 * cycles s^11 ≤ 2 * 10 ^ 144 * cycles s ^ 72
      have hz := h.cycle_one
      gcongr <;> norm_num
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
  have cube : 64 * pulse s ^ 6 * (mesh s)^3 * ratio s ≤ v594492 s^75 * tariff s := by
    have z : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
    calc
      _ = (512 * 10^121 * cycles s^61) * v594492 s^75 := by
        rw [mesh,slender,accuracy,pulse,ratio]
        field_simp
        ring
      _ ≤ _ := by
        rw [show tariff s = 10^125 * cycles s^61 by unfold tariff spread friction; ring,
          mul_comm (v594492 s^75)]
        gcongr; norm_num
  have b : 32 * pulse s ^ 6 * (mesh s)^3 * ratio s ≤ s.lam * v594492 s ^ 24 * tariff s := by
    linarith only [cube,
      mul_le_mul_of_nonneg_right h.lower (mul_nonneg (pow_nonneg hp.le 24) h.tariff_pos.le)]
  have pp := h.pulse_pos
  have hf := h.tariff_pos
  unfold chargeRate energyFee credit order rim
  field_simp
  linarith only [b, mul_pos (mul_pos lp (pow_pos hp 24)) hf]

theorem start_cost : chargeRate s * s.lam ^ 2 ≤ countSites s := by
  have b : 8 ≤ s.lam^2 * v594492 s ^ 22 * tariff s :=
    le_trans (by linarith only [h.friction_floor,mul_le_mul_of_nonneg_right h.spread_one h.friction_pos.le, show tariff s = spread s * friction s by rfl]) (le_mul_of_one_le_left h.tariff_pos.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [h.scale])) (one_le_pow₀ h.one)))
  have lp := h.positive
  have hp := h.pos
  have fp := h.tariff_pos
  have np := h.sites_pos
  unfold chargeRate credit
  field_simp
  linarith only [b]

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
    linarith only [hc]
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

theorem log_sites : Real.log (8 * countSites s) ≤ 16 * pulse s := by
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
  linarith only [h.pulse_log,h.pulse_big,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]

theorem score_bound {a : ℝ} (ha : score (mesh s) a ≤ 8 * countSites s) :
    a ≤ depth s := by
  have hm := h.mesh_pos
  have v := Real.log_le_log (score_pos _ _) ha
  rw [score,Real.log_exp] at v
  have b := (div_le_iff₀ hm).mp (v.trans h.log_sites)
  exact (smooth_right _ _).trans (b.trans h.deep)

end Window
end ErdosWoods.Three.Residue
