import Three.Window.Rule
import Three.Refine.Sharp

/-!
# Choosing the comparison height from the repeated divisor

The common height is just above log U. The face and back exponents,
even after rounding, can be charged to the complementary part of the
cubic by adding the reserved multiplicity of U. The height estimate for
T and W follows from the upper rounding bound on that same multiplicity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open Real Ambient Bridge
open Grouped (Data level)
open w439130 w439130.w873140
open Refine (smallCharge floorHeight smallCharge_pos)
open private Refine.large Refine.log_q Refine.grid_room Refine.relax Refine.loss from Three.Refine.Sharp
open Rule (nums powers Label small_cost intHeight_nat s_log num_cost tiny)
variable {N q : ℕ}

def activeHeight (a : Data N) := 1000000/999994 * log a.U

theorem floor_U (a : Data N) : 177342 * log N ≤ 100000 * log a.U := by
  have low : ((177342:ℕ):ℝ) * log N ≤ 100000 * log a.U := a.lower
  simpa only [Nat.cast_ofNat] using low

theorem room (a : Data N) (hn : 2 ≤ N) :
    1773420/999994 * log N ≤ activeHeight a ∧ activeHeight a ≤ 7*log N := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  unfold activeHeight
  constructor <;> linarith only [floor_U a,a.upper hn,hp]

private theorem reserve (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (v : Grouped.Coin → ℕ) (hv : ∀ i, v i ≤ 1) :
    Grouped.exponent a q v + a.mass q ≤ Blocks.Data.target q N := by
  rw [← a.full hq hn]
  unfold Grouped.exponent Blocks.Data.mass Blocks.moment
  erw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  change v i + (Grouped.bucket.weight a.row i - 1) ≤ Grouped.bucket.weight a.row i
  have h := Grouped.bucket.positive a.row i
  have hi := hv i
  omega

private theorem mass_range (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) :
    log a.U ≤ a.mass q * log q ∧ a.mass q * log q ≤ log a.U + 116 * log q := by
  have nz := Nat.pos_of_dvd_of_pos a.dvd (Blocks.cubic_pos hn)
  have z : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨h,k⟩ := a.repeated_bounds hq
  have low := log_le_log (by positivity : (0:ℝ) < a.U)
    (by exact_mod_cast h : (a.U:ℝ) ≤ (q:ℝ)^a.mass q)
  have high := log_le_log (by positivity : (0:ℝ) < (q:ℝ)^a.mass q)
    (by exact_mod_cast k : (q:ℝ)^a.mass q ≤ a.U * (q:ℝ)^116)
  rw [log_pow] at low
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at high
  exact ⟨low,high⟩

private theorem fits (a : Data N) (hn : 2 ≤ N) (high : floorHeight ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10) (i : Axis) :
    den a q i * log q ≤ ((coeff i:ℝ) - 1/scale) * activeHeight a := by
  have l := Refine.loss high hq qt
  have hq' := log_pos (by exact_mod_cast hq : (1:ℝ) < q)
  have hp := Refine.large.trans high
  have hb := s_log hn hq
  have hh := floor_U a
  obtain ⟨hU,sU⟩ := room a hn
  obtain ⟨lo,hi⟩ := mass_range a hn hq
  have hj : 0 < activeHeight a := by linarith only [hp,hU]
  have tiny' : 1/(scale:ℝ) ≤ 1/10000000000 := by norm_num [scale]
  have t := mul_le_mul_of_nonneg_right tiny' hj.le
  have eq : 999994 * activeHeight a = 1000000 * log a.U := by unfold activeHeight;ring
  have short (v : Grouped.Coin → ℕ) (hv : ∀ k, v k ≤ 1) :
      Grouped.exponent a q v * log q ≤ (1-1/(scale:ℝ))*activeHeight a := by
    have z : (Grouped.exponent a q v:ℝ) + a.mass q ≤ 3*(43*(level q N:ℝ)) := by
      exact_mod_cast reserve a hq hn v hv
    have b := mul_le_mul_of_nonneg_right z hq'.le
    linarith only [b,t,hb,lo,hh,hU,hp,l]
  change _ ≤ (rowPrice i - 1/scale) * _
  cases i with
  | x k =>
    simpa only [den,rowPrice,unit,Nat.cast_ofNat,div_self (by norm_num : (30100000:ℝ) ≠ 0)]
      using short _ (Grouped.face_one k)
  | z k =>
    simpa only [den,rowPrice,unit,Nat.cast_ofNat,div_self (by norm_num : (30100000:ℝ) ≠ 0)]
      using short _ (Grouped.back_one k)
  | _ =>
    simp only [den,rowPrice,unit]
    push_cast
    linarith only [t,l,hp,hh,hU,hb,hi,eq,hq']

private theorem affordable (a : Data N) (hn : 2 ≤ N) (high : floorHeight ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10) (v : Label) (i : Axis) :
    powers a q v i * log q ≤ ((coeff i:ℝ) - 1/scale) * activeHeight a ∧
    smallCharge * (v023688 (nums a q v i) - powers a q v i * log q) ≤ activeHeight a := by
  have h := Refine.large.trans high
  have hJ := (room a hn).1
  have small {y : ℤ} (hy : v023688 y ≤ 100000) :
      0 ≤ ((coeff i:ℝ) - 1/scale) * activeHeight a ∧ smallCharge * v023688 y ≤ activeHeight a := by
    refine ⟨mul_nonneg (by linarith only [tiny,(coeff_range i).1]) (by linarith only [h,hJ]),?_⟩
    have le := mul_le_mul_of_nonneg_left hy smallCharge_pos.le
    linarith only [le,h,hJ,Refine.grid_room high]
  cases v with
  | orig =>
    simp only [nums,powers,Pi.zero_apply,Nat.cast_zero,zero_mul,sub_zero]
    exact small (by norm_num [v023688])
  | node j =>
    simp only [nums,powers,Pi.zero_apply,Nat.cast_zero,zero_mul,sub_zero]
    exact small (small_cost a j i)
  | goal =>
    refine ⟨fits a hn high hq qt i,?_⟩
    rw [nums,powers]
    have b := mul_le_mul_of_nonneg_left (num_cost a hn hq i) smallCharge_pos.le
    linarith only [b,Refine.log_q high hq qt,h,hJ]

theorem eligible {D : ℕ} (hd : D ≤ smallCharge) (a : Data N)
    (hn : 2 ≤ N) (high : floorHeight ≤ log N) (hq : 1 < q)
    (qt : (q:ℝ) ≤ 2*(activeHeight a)^10)
    (avoid : ¬(q:ℤ) ∣ (Blocks.cubic N:ℤ)) :
    E.w077423 table D (activeHeight a) q (nums a q) (powers a q) := by
  have lo := (room a hn).1
  have h := Refine.large.trans high
  have z : 0 ≤ activeHeight a := by linarith only [lo,h]
  have qt' := qt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z (room a hn).2 10)
    (by norm_num : (0:ℝ) ≤ 2))
  constructor
  · rfl
  · intro v i
    obtain ⟨h₁,h₂⟩ := affordable a hn high hq qt' v i
    exact ⟨h₁,Refine.relax hd z h₂⟩
  · intro v hv
    change v ≠ Label.goal at hv
    cases v
    · rfl
    · exact (hv rfl).elim
    rfl
  · intro r hr i
    obtain rfl := one_rule hr
    exact .inl rfl
  intro r hr
  obtain rfl := one_rule hr
  refine ⟨?_,List.pairwise_singleton _ factor⟩
  intro f hf
  obtain rfl := one_factor hf
  have nz := Nat.pos_of_dvd_of_pos a.dvd (Blocks.cubic_pos hn)
  change 0 < num a q .W ∧ ¬(q:ℤ) ∣ num a q .W ∧ v023688 (num a q .W) ≤ activeHeight a
  rw [num,intHeight_nat nz]
  refine ⟨by exact_mod_cast nz,fun hh => avoid (hh.trans (by exact_mod_cast a.dvd)),?_⟩
  unfold activeHeight
  linarith only [floor_U a,h]

#print axioms eligible
end ErdosWoods.Three.Window
