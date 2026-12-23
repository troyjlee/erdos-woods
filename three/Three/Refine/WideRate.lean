import Three.Refine.WideFees

/-!
# Sum of the ordered charges

At most seven second-level translations encounter 0, …, 6 previous
translations. We pay a geometric progression for them and a
fixed rate for the remaining eleven. This leaves at least 1/125.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Refine.Wide
open w439130 w439130.w873140
open Volume Volume.Two Ambient Threshold
open Box (Labels count upperOnly order_le)
open private components long_count from Three.Volume.Coordinates

def fixed (j : ℕ) : ℝ := if j = 0 then 4/10000 else 0

def varying (i : ℕ) : ℝ :=
  if i < 8 then 8581/100000 * (106014/100000)^i else 0

theorem fixed_nonneg (j : ℕ) : 0 ≤ fixed j := by
  unfold fixed;split <;> norm_num

theorem varying_nonneg (i : ℕ) : 0 ≤ varying i := by
  unfold varying;split <;> positivity

private theorem exponential (n : ℕ) {x a : ℝ} (hx : 0 ≤ x) (h : n + x ≤ a) :
    (271828/100000:ℝ)^n * (∑ i ∈ Finset.range 6, x^i / i.factorial) ≤ Real.exp a := by
  calc
    _ ≤ Real.exp 1^n * Real.exp x :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) n)
        (Real.sum_le_exp_of_nonneg hx 6) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ _ := by rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,mul_one];exact h


private theorem growth : Real.exp (5839/100000) ≤ 106014/100000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 94161/100000) 10
  rw [show (5839:ℝ)/100000 = 1-94161/100000 by norm_num,Real.exp_sub,
    div_le_iff₀ (Real.exp_pos _)]
  refine Real.exp_one_lt_d9.le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num)))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem low_loss :
    Real.exp (-(2*a-1852/100000)^2/4) * Real.exp (34/100000+27*(5839/100000)) ≤ fixed 0 := by
  let z := (2*a-1852/100000)^2/4 - (34/100000+27*(5839/100000))
  rw [←Real.exp_add, show -(2*a-1852/100000)^2/4+(34/100000+27*(5839/100000)) = -z
    by unfold z;ring, Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exponential 7 (a := z) (by norm_num [z,a] : 0 ≤ z-7) (by norm_num)) (fixed_nonneg 0))
  norm_num [z,a,Finset.sum_range_succ,Nat.factorial,fixed]

private theorem base :
    Real.exp (-(a-1852/100000)^2/4) * Real.exp (34/100000) ≤ 8581/100000 := by
  let z := (a-1852/100000)^2/4 - 34/100000
  rw [←Real.exp_add,show -(a-1852/100000)^2/4+34/100000 = -z by unfold z;ring,
      Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exponential 2 (a := z) (by norm_num [z,a] : 0 ≤ z-2) (by norm_num)) (by norm_num))
  norm_num [z,a,Finset.sum_range_succ,Nat.factorial]

theorem high_loss {i : ℕ} (hi : i < 8) :
    Real.exp (-(a-1852/100000)^2/4) *
      Real.exp (34/100000+(i:ℝ)*(5839/100000)) ≤ varying i := by
  rw [Real.exp_add,Real.exp_nat_mul,←mul_assoc]
  simp only [varying,hi,↓reduceIte]
  exact mul_le_mul base (pow_le_pow_left₀ (Real.exp_pos _).le growth _)
    (by positivity) (by norm_num)

theorem early5 {I : Finset Labels} (hI : upperOnly I) (β : Labels)
    (hj : β.1.2 = 1) (hβ : β ∉ I) : I.card < 5 := by
  let U := Finset.univ.filter (fun γ : Labels => γ.1.2 = 1)
  have h : I ⊂ U := by
    refine ⟨fun γ hγ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI γ hγ⟩,
      fun h => hβ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))⟩
  apply (Finset.card_lt_card h).trans_le
  unfold U
  rw [Finset.card_filter]
  change (∑ β : G.w036615 depth, if β.1.2 = 1 then 1 else 0) ≤ 5
  rw [←Equiv.sum_comp components,Fintype.sum_sum_type]
  change (∑ _ : Axis, (0:ℕ)) + (∑ _ : {i : Axis // depth i = 2}, (1:ℕ)) ≤ 5
  simp [long_count]

theorem early7 {I : Finset Labels} (hI : upperOnly I) (β : Labels)
    (hj : β.1.2 = 1) (hβ : β ∉ I) : I.card < 7 := (early5 hI β hj hβ).trans_le (by decide)

theorem early {I : Finset Labels} (hI : upperOnly I) (β : Labels)
    (hj : β.1.2 = 1) (hβ : β ∉ I) : I.card < 8 := (early7 hI β hj hβ).trans_le (by decide)

theorem rate :
    (∑ β : Labels, fixed β.1.2) + (∑ i ∈ Finset.range (Fintype.card Labels), varying i) ≤
      124/125 := by
  change (∑ β : G.w036615 depth, fixed β.1.2) + _ ≤ _
  rw [←Equiv.sum_comp components,Fintype.sum_sum_type]
  change (∑ _ : Axis, fixed 0) + (∑ _ : {i : Axis // depth i = 2}, fixed 1) + _ ≤ _
  rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,long_count,
    Rule.axis_card,count]
  norm_num [Finset.sum_range_succ,varying,fixed]

end ErdosWoods.Three.Refine.Wide
