import Three.Rule.Valid
import Three.Bridge.Spaces

/-!
# Reweighting the two distinguished coordinates

The denominator of each weight stays fixed. Only S and Y change as
the choice of height moves from seven times log N to just above log U.
The comparison below converts the old polynomial witness in one step
without charging its increased weight on the other coordinates.
-/

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Window
open Simultaneous Ambient Bridge
open w357961.w560388.w846893

def unit : Axis → ℕ
  | .s => 394811
  | .y => 55*394811
  | _ => 38500000

def rowPrice (i : Axis) : ℝ := (unit i:ℝ) / 38500000
def prices (p : ℕ) (j : Index) := standard p j * unit j.val.1
def coeff (i : Axis) : ℝ≥0 := ⟨rowPrice i,by unfold rowPrice;positivity⟩

theorem coeff_range (i : Axis) : 1/1000 ≤ (coeff i:ℝ) ∧ (coeff i:ℝ) ≤ 1 := by
  change 1/1000 ≤ rowPrice i ∧ rowPrice i ≤ 1
  cases i <;> norm_num [rowPrice,unit]

theorem coeff_le (i : Axis) : coeff i ≤ 1 :=
  NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_one] using (coeff_range i).2)

theorem coeff_ok (i : Axis) :
    2/(scale:ℝ) ≤ coeff i ∧ (coeff i:ℝ) ≤ 2 - 1/(scale:ℝ) := by
  have h := coeff_range i
  rw [show 2/(scale:ℝ) = 2*(1/(scale:ℝ)) by ring]
  constructor <;> linarith only [Rule.tiny,h]

theorem standard_cost (p : ℕ) (K : Type) [Field K] :
    Threshold.Dominated (cost K (standard p)) (cost K (prices p)) := by
  apply Ambient.compare
  intro i
  exact Nat.mul_le_mul_left (standard p i)
    (show unit i.val.1 ≤ 38500000 by cases i.val.1 <;> simp [unit])

private theorem le_unit (i : Axis) :
    unit i*100001 ≤ scaled i*394811 := by
  cases i <;> simp only [unit,scaled] <;> norm_num

theorem revalue {p : ℕ} {K : Type} [Field K] {P : RingAt K}
    (h : (cost K (tau p)).le (96126358*p*100001) P) :
    (cost K (prices p)).le (96126358*p*394811) P := by
  intro d hd
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 100001)
  refine le_trans ?_ ((Nat.mul_le_mul_right 394811 (h d hd)).trans_eq (Nat.mul_right_comm _ _ _))
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,
    Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [smul_eq_mul,prices,tau,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (le_unit i.val.1))

theorem weighted_cost {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {P : RingAt K} {L : ℝ}
    (hL : 0 < L) :
    Threshold.Below (cost K (prices p)) (L*p*38500000) P ↔ P ∈ w240864 p depth K rowPrice L := by
  have hp := (Fact.out : p.Prime).pos
  rw [mul_assoc]
  refine below_iff ?_ (by positivity) hL
  intro j
  rw [prices,Nat.cast_mul,standard_eq,rowPrice]
  ring

#print axioms revalue
end ErdosWoods.Three.Window
