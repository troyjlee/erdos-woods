import OrdersWavesScale
import SelectedArchiveCount

/-! # Shallow prior depths at the selected and remote primes -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith NeutralSubstitution
open Radicals.Active
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] (s : Shape) (small remote : Finset (FinPlace K))
  (G : ℕ)

def priorDepth (v : FinPlace K) : ℝ :=
  if v ∈ small then (G:ℝ)^110 / time G else
  if v ∈ remote then halfPower s * (log v.resPrime.val/v.resPrime.val) / time G else 1

variable {s small remote G}

theorem priorDepth_range (h₁ : 1 ≤ G) (hs : halfPower s ≤ G)
    (small remote : Finset (FinPlace K)) (v : FinPlace K) :
    priorDepth s small remote G v ∈ Set.Ioc (0:ℝ) 1 := by
  have hg : (1:ℝ) ≤ G := by exact_mod_cast h₁
  have hp : (0:ℝ) < G := zero_lt_one.trans_le hg
  have ht : 0 < time G := pow_pos hp _
  have hp' := prime_pos v.resPrime
  have hq := prime_log_pos v.resPrime
  have he : 0 < halfPower s := by unfold halfPower; positivity
  rw [Set.mem_Ioc,priorDepth]
  split_ifs
  · exact ⟨by positivity, div_le_one_of_le₀ (power_le hg (by decide)) ht.le⟩
  · refine ⟨by positivity, div_le_one_of_le₀ ?_ ht.le⟩
    have hr : log v.resPrime.val / v.resPrime.val ≤ 1 :=
      div_le_one_of_le₀ (Real.log_le_self hp'.le) hp'.le
    refine (mul_le_of_le_one_right he.le hr).trans (hs.trans ?_)
    simpa only [pow_one,time] using power_le hg (by decide : 1 ≤ 300)
  · norm_num



theorem priorDepth_near {v : FinPlace K} (hs : v ∈ small) (h₀ : 0 < G) :
    priorDepth s small remote G v * time G = (G:ℝ)^110 ∧
    priorDepth s small remote G v * span G = (G:ℝ)^60 := by
  have ht : time G ≠ 0 := by unfold time;positivity
  rw [priorDepth,ite_eq_left hs,div_mul_cancel₀ _ ht,div_mul_eq_mul_div]
  refine ⟨rfl,(div_eq_iff ht).mpr ?_⟩
  unfold time span
  rw [←pow_add,←pow_add]

theorem priorDepth_remote {v : FinPlace K} (hs : v ∈ remote)
    (d : Disjoint small remote) (h₀ : 0 < G) :
    priorDepth s small remote G v * time G = halfPower s * (log v.resPrime.val/v.resPrime.val) := by
  have ht : time G ≠ 0 := by unfold time;positivity
  rw [priorDepth,ite_eq_right (disjoint_left.mp d.symm hs),ite_eq_left hs,div_mul_cancel₀ _ ht]

theorem priorDepth_sum (d : Disjoint small remote)
    (hs : (∑ v ∈ small, v.place.weight) ≤ G)
    (hr : (∑ v ∈ remote, v.place.weight * (log v.resPrime.val/v.resPrime.val)) ≤ (G:ℝ)^10)
    (hh : halfPower s ≤ G) (hg : (12:ℝ) ≤ G) :
    (∑ v ∈ small ∪ remote, v.place.weight * priorDepth s small remote G v) ≤ 1/(G:ℝ)^180 := by
  have h₀ : (1:ℝ) ≤ G := le_trans (by norm_num) hg
  have hp : 0 < G := lt_of_lt_of_le zero_lt_one (by exact_mod_cast h₀)
  have he : 0 < halfPower s := by unfold halfPower;positivity
  have hsum : (∑ v ∈ small ∪ remote, v.place.weight * priorDepth s small remote G v) * time G =
      (∑ v ∈ small, v.place.weight) * G^110 +
      halfPower s * (∑ v ∈ remote, v.place.weight * (log v.resPrime.val/v.resPrime.val)) := by
    rw [sum_union d,add_mul,sum_mul,sum_mul,sum_mul,mul_sum]
    refine congrArg₂ (·+·) (sum_congr rfl fun v hv => ?_) (sum_congr rfl fun v hv => ?_)
    · rw [mul_assoc,(priorDepth_near hv hp).1]
    · rw [mul_assoc,priorDepth_remote hv d hp,mul_left_comm]
  refine le_of_mul_le_mul_right ?_ (show 0 < time G by unfold time; positivity)
  rw [hsum,one_div,inv_mul_eq_div]
  calc
    _ ≤ (G:ℝ)*G^110 + halfPower s * (G:ℝ)^10 := by gcongr
    _ ≤ (G:ℝ)^111 + (G:ℝ)^11 := by
      rw [pow_succ' (G:ℝ) 110,pow_succ' (G:ℝ) 10]
      gcongr
    _ ≤ 2*(G:ℝ)^111 := by linarith only [power_le h₀ (by decide : 11 ≤ 111)]
    _ ≤ (G:ℝ)^120 := absorb h₀ (by decide) ((by norm_num : (2:ℝ) ≤ 12).trans hg)
    _ = time G / (G:ℝ)^180 := by
      rw [eq_div_iff (by positivity),←pow_add]
      rfl

#print axioms priorDepth_sum
end ErdosWoods.Comparison.Orders.Tree.Tuning
