import Three.Residue.Amplification
import Three.Residue.Primes
import Three.Residue.BalancedRound

/-!
# Quantitative reserve for the balanced energy argument

We choose interpolation order ⌈λ t⁵⁴⌉. The degree increment at
each step is at most λ³ t⁶⁰. The scalar multiplying the degree in
the potential is chosen so that a single such increment is
negligible compared with its reserve.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def mesh [v080436] (s : Sc) := v594492 s ^ 54
def energyFee [v080436] (s : Sc) := s.lam^3 * v594492 s ^ 60
def countSites (s : Sc) : ℝ := w716020 10 s.J
def chargeRate [v080436] (s : Sc) := 8 * countSites s / credit s
def cap [v080436] (s : Sc) (k : ℕ) : ℝ := 5 + (k:ℝ) * (129/(mesh s)^2)

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem mesh_large : 10 ≤ mesh s :=
  (show 10 ≤ v594492 s by linarith only [h.big]).trans (le_self_pow₀ h.one (by decide))

theorem mesh_pos : 0 < mesh s := by linarith only [h.mesh_large]

theorem mesh_small : (mesh s)^2 ≤ s.lam := by
  rw [mesh,←pow_mul]; exact h.room (by decide)

theorem mesh_bound : mesh s ≤ s.lam :=
  (le_self_pow₀ (by linarith only [h.mesh_large]) two_ne_zero).trans h.mesh_small

theorem sites_pos : 0 < countSites s := Nat.cast_pos.mpr h.prime_pos

theorem rate_pos : 0 < chargeRate s := div_pos (mul_pos (by norm_num) h.sites_pos) h.credit_pos

theorem rate_cost : chargeRate s * energyFee s ≤ countSites s / (mesh s)^2 := by
  have b : 8 * v594492 s ^ 93 ≤ s.lam := h.absorb (by linarith only [h.big]) (by decide)
  have hp := h.pos
  have lp := h.positive
  have np := h.sites_pos
  unfold chargeRate energyFee mesh credit
  field_simp
  linarith only [b]

theorem start_cost : chargeRate s * s.lam ^ 2 ≤ countSites s := by
  have b : 8 ≤ s.lam^2 * v594492 s ^ 75 :=
    le_trans (by linarith only [h.tl,h.big] : (8:ℝ) ≤ s.lam)
      ((le_self_pow₀ (by linarith only [h.scale]) two_ne_zero).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h.one)))
  have hp := h.pos
  have lp := h.positive
  have np := h.sites_pos
  unfold chargeRate credit
  field_simp
  linarith only [b]

theorem rate_bound {a : ℝ} (e : chargeRate s * a ≤ 8*countSites s) : a ≤ credit s := by
  apply le_of_mul_le_mul_left _ h.rate_pos
  rw [chargeRate,div_mul_cancel₀ _ h.credit_pos.ne']
  exact e

theorem deep : v594492 s ^ 56 ≤ depth s := by
  have ht := h.pos
  have ha : 1 ≤ cycles s := h.cycle_one
  have hz : 0 < cycles s := zero_lt_one.trans_le ha
  rw [depth,le_div_iff₀ ht,←div_le_iff₀' h.slender_pos]
  calc
    _ = (10^44 * cycles s ^ 20) * v594492 s ^ 108 := by
      rw [slender,accuracy]
      field_simp
      ring
    _ ≤ v594492 s * v594492 s ^ 108 := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.size.window) (by positivity)
      change 10 ^ 44 * cycles s ^ 20 ≤ 2 * 10 ^ 144 * cycles s ^ 72
      gcongr <;> norm_num
    _ = v594492 s ^ 109 := (pow_succ' _ _).symm
    _ ≤ _ := h.span

theorem depth_large : 100 ≤ depth s :=
  le_trans (by linarith only [h.big] : (100:ℝ) ≤ v594492 s)
    ((le_self_pow₀ h.one (by decide)).trans h.deep)

theorem steps_max {k : ℝ} (e : 50 * slender s ^ 2 * k ≤ v594492 s ^ 4) :
    50*k ≤ v594492 s ^ 107 := by
  have ht := h.pos
  have ha : 1 ≤ cycles s := h.cycle_one
  have hz : 0 < cycles s := zero_lt_one.trans_le ha
  calc
    _ ≤ v594492 s ^ 4 / slender s ^ 2 := by
      rw [le_div_iff₀ (pow_pos h.slender_pos 2)]
      linarith only [e]
    _ = (10^88 * cycles s ^ 40) * v594492 s ^ 106 := by
      rw [slender,accuracy]
      field_simp
      ring
    _ ≤ v594492 s * v594492 s ^ 106 := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.size.window) (by positivity)
      change 10 ^ 88 * cycles s ^ 40 ≤ 2 * 10 ^ 144 * cycles s ^ 72
      gcongr <;> norm_num
    _ = _ := (pow_succ' _ _).symm

theorem cap_good {k : ℕ} (e : 50 * slender s ^ 2 * k ≤ v594492 s ^ 4) :
    cap s k ≤ 7 := by
  have ht := h.pos
  have ee := h.steps_max e
  have b : 129 * (k:ℝ) ≤ 2 * (mesh s)^2 := by
    rw [mesh,←pow_mul, show 54*2 = 107+1 by decide,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right h.big (pow_nonneg ht.le 107),ee,
      (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  rw [cap,←mul_div_assoc,←le_sub_iff_add_le',div_le_iff₀ (pow_pos h.mesh_pos _)]
  linarith only [b]

theorem log_sites : Real.log (8 * countSites s) ≤ 16 * v594492 s := by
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
  linarith only [h.size.logJ,h.big,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]

theorem score_bound {a : ℝ} (ha : score (mesh s) a ≤ 8 * countSites s) :
    a ≤ depth s := by
  have hm := h.mesh_pos
  have v := Real.log_le_log (score_pos _ _) ha
  rw [score,Real.log_exp] at v
  have b := (div_le_iff₀ hm).mp (v.trans h.log_sites)
  refine (smooth_right _ _).trans (b.trans (le_trans ?_ h.deep))
  rw [mesh,mul_assoc,←pow_succ',show 56 = 55+1 by decide,pow_succ' _ 55]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (pow_nonneg h.pos.le _)

end Window
end ErdosWoods.Three.Residue
