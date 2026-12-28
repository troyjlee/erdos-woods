import Three.Residue.Reserve
import Three.Residue.MinorStep

/-!
# A uniform taper budget through the energy iteration

In each step the rescaling grows by a factor k/(k−4), where the order k
is at least the mesh squared times five. This cost fits in one hundredth
of the increase in the normalized joint budget. Thus the total rescaling
is at most 1.07, small enough to fit the remaining height and mass margins.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

variable [v080436] {s : Sc} {M : ℝ≥0} {a : ℝ}

theorem Window.after_cost (h : Window s) (hM : 1 ≤ M) (ha : a ≤ 7)
    (hMa : (M:ℝ) ≤ 1 + a/100) {k : ℕ} (hk : s.lam * order s ≤ k) :
    1 ≤ after k M ∧ ((after k M):ℝ) ≤ 1 + (a + 129/(mesh s)^2)/100 := by
  have big : (8:ℝ) ≤ k := by linarith only [h.probe_big,hk]
  have k₄ : (4:ℝ≥0) ≤ k := by exact_mod_cast (show (4:ℝ) ≤ k by linarith)
  have n : 0 < (k:ℝ)-4 := by linarith
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have id : ((after k M):ℝ) = (M:ℝ) + 4*M/(k-4:ℝ) := by
    rw [after,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_sub k₄]
    push_cast
    field_simp
    ring
  have bound : 4*(M:ℝ)/(k-4:ℝ) ≤ 1/(mesh s)^2 := by
    have hh := h.mesh_pos
    rw [div_le_div_iff₀ n (by positivity)]
    have b : 4*(M:ℝ) ≤ 9/2 := by linarith only [ha,hMa]
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (mesh s)),
      h.probe, hk,sq_nonneg (mesh s),
      show 10 ≤ (mesh s)^2 by nlinarith only [h.mesh_large]]
  constructor
  · rw [←NNReal.coe_le_coe,id,NNReal.coe_one]
    exact hM'.trans (le_add_of_nonneg_right (div_nonneg (by positivity) n.le))
  rw [id,show 129/(mesh s)^2 = 129*(1/(mesh s)^2) by ring]
  linarith only [bound,hMa,one_div_nonneg.mpr (sq_nonneg (mesh s))]

theorem Window.reserve_taper (h : Window s) {D : ℝ}
    (hb : chargeRate s * D ≤ a * countSites s)
    (ha : a ≤ 7) (hMa : (M:ℝ) ≤ 1 + a/100) : M * D ≤ credit s := by
  apply h.rate_bound
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hb (NNReal.coe_nonneg M)).trans ?_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.sites_pos.le
  linarith only [mul_le_mul_of_nonneg_left ha (NNReal.coe_nonneg M),hMa,ha]

theorem Window.pulse_half (h : Window s) : 2 * pulse s ≤ v594492 s := by
  have q := h.cycle_one
  refine le_trans ?_ h.size.window
  change 2 * (21 * cycles s) ≤ 2 * 10^144 * cycles s ^ 72
  rw [←mul_assoc]
  exact mul_le_mul (by norm_num) (le_self_pow₀ q (by decide)) (by linarith) (by norm_num)

end ErdosWoods.Three.Residue
