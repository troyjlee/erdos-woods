import Three.Rule.Leaves

/-! # Checking all the boundedness conditions for the single rule -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open Blocks (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}


theorem axis_card : Fintype.card Axis = 13 := by decide +kernel

theorem scale_cast : (scale:ℝ) = 2^600 := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]

theorem allowance_eq : 1/(scale:ℝ) = allowance := by rw [scale_cast,allowance]

theorem scale_big : (100000000:ℝ) ≤ scale := by
  exact_mod_cast (show 100000000 ≤ scale by decide +kernel)

theorem coeff_range (i : Axis) : 1/1000 ≤ (coeff i:ℝ) ∧ (coeff i:ℝ) ≤ 1 := by
  change 1/1000 ≤ heights i ∧ heights i ≤ 1
  cases i <;> norm_num [heights,scaled]

theorem coeff_le (i : Axis) : coeff i ≤ 1 :=
  NNReal.coe_le_coe.mp (by simpa only [NNReal.coe_one] using (coeff_range i).2)

theorem tiny : 1/(scale:ℝ) ≤ 1/100000000 := by
  exact one_div_le_one_div_of_le (by norm_num) scale_big

theorem coeff_ok (i : Axis) :
    2/(scale:ℝ) ≤ coeff i ∧ (coeff i:ℝ) ≤ 2 - 1/(scale:ℝ) := by
  have h := coeff_range i
  rw [show 2/(scale:ℝ) = 2*(1/(scale:ℝ)) by ring]
  constructor <;> linarith only [tiny,h]

def Valid : Atom → Prop := w667447.v364617 scale
def Small : Atom → Prop := w667447.w231743 table.small

theorem main_ok : main.v783589 (fun a => Valid a ∧ Small a) := by
  have d : 0 ≤ gamma ∧ gamma ≤ scale := by
    unfold gamma e
    constructor <;> linarith only [scale_big]
  apply condition
  · intro j
    exact ⟨⟨⟨.s,Finset.mem_univ _⟩,by unfold e;norm_num,by unfold e;linarith only [scale_big]⟩,
      (show Label.node j ≠ .goal from by intro h;cases h)⟩
  · exact ⟨⟨⟨.r,by decide⟩,by unfold e;norm_num,by unfold e;linarith only [scale_big]⟩,
      (show Label.orig ≠ .goal from by intro h;cases h)⟩
  · exact ⟨⟨⟨.W,by decide⟩,by unfold price e;norm_num,
      by unfold price e;linarith only [scale_big]⟩,
      (show Label.orig ≠ .goal from by intro h;cases h)⟩
  refine ⟨⟨coeff_le,⟨.W,?_⟩,d⟩,True.intro⟩
  apply NNReal.coe_le_coe.mp
  change (((1/2:ℝ≥0)):ℝ) ≤ heights .W
  norm_num [heights,scaled]

theorem main_valid : main.v783589 (w667447.v364617 scale) :=
  w689164.v783589.mono (fun _ h => h.1) main_ok

theorem table_ok : table.v855993 := by
  constructor
  · change Fintype.card Axis ≤ scale ∧ 2 ≤ scale ∧ 0 < scale
    rw [axis_card]
    decide +kernel
  · exact ⟨Axis.s⟩
  · exact fun i => ⟨depth_pos i,depth_le i⟩
  · exact coeff_ok
  · exact (show Label.orig ≠ .goal from by intro h;cases h)
  · change w756867 main + 0 ≤ scale
    rw [Nat.add_zero]
    exact main_small
  intro r hr
  obtain rfl := one_rule hr
  refine ⟨⟨⟨.s,Finset.mem_univ _⟩,?_,?_⟩,main_ok,?_⟩
  · change 0 ≤ 6*e;unfold e;norm_num
  · change 6*e ≤ scale;unfold e;linarith only [scale_big]
  intro f hf
  obtain rfl := one_factor hf
  exact ⟨rfl,price_pos.le⟩

theorem start_ok : w522312 table start e := by
  intro r hr
  obtain rfl := one_rule hr
  change 2*e ≤ 3*e ∧ 3*e ≤ scale ∧ 2*e ≤ 6*e ∧ main.v783589 (w714560 (2*e))
  refine ⟨by unfold e;norm_num,by unfold e;linarith only [scale_big],by unfold e;norm_num,?_⟩
  apply condition
  · intro j;change 2*e ≤ 30*e;linarith only [e_pos]
  · change 2*e ≤ 6*e;linarith only [e_pos]
  · change 2*e ≤ price+6*e;linarith only [price_pos,e_pos]
  trivial

#print axioms table_ok
#print axioms start_ok
end ErdosWoods.Three.Rule
