import OrdersSweepDiscrepancy

/-! # Two-sided discrepancy estimates from one-sided sweep estimates -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep

open Real Finset
open scoped Classical BigOperators

variable {R : Type} [Fintype R] [Nonempty R]
variable {a x y : R → ℝ} {f : (R → ℝ) → ℝ}
variable {p : R → Finset R} {T ε δ B V L : ℝ}

namespace Accurate
variable (F : Accurate p T ε V L f a)

include F in
theorem from_below (hx : valid p T x) (hB : 0 ≤ B)
    (h : 𝔼 i, max 0 ((𝔼 j, x j) - x i - B) ≤ δ) :
    discrepancy f a x ≤ ε + (B+δ)*L + δ*V := by
  let m := 𝔼 j, x j
  let t := max 0 (m-B)
  let y := fun i => max (x i) t
  have hT : m ≤ T := expect_le univ_nonempty fun i _ => (hx.1 i).2
  have ht : 0 ≤ t := le_max_left _ _
  have ht' : t ≤ T := max_le ((expect_nonneg fun i _ => (hx.1 i).1).trans hT)
    ((sub_le_self m hB).trans hT)
  have hc : (𝔼 i, (y i - x i)) ≤ δ := by
    apply le_trans _ h
    refine expect_le_expect fun i _ => ?_
    change max _ (max 0 (m-B)) - x i ≤ _
    rw [←max_assoc,max_eq_left (hx.1 i).1,←max_sub_sub_right,sub_self]
    exact le_of_eq <| congrArg (max 0) (by unfold m;ring)
  have hb : (𝔼 i, (y i - t)) ≤ B+δ := by
    rw [expect_sub_distrib] at hc ⊢
    rw [expect_const univ_nonempty]
    have hm : (𝔼 i, x i) - B ≤ t := le_max_right _ _
    linarith only [hc,hm]
  have hy := high_valid ht ht' hx
  have h₁ := F.clipped hx hy (fun i => le_max_left _ _)
  have h₂ := F.paid (constant_valid ht ht') hy (fun i => le_max_right _ _)
  linarith only [h₁,h₂,(abs_le.mp (F.uniform t ht ht')).2,
    mul_le_mul_of_nonneg_right hb F.loss,mul_le_mul_of_nonneg_right hc F.size]

include F in
theorem from_above (hx : valid p T x) (hB : 0 ≤ B)
    (h : 𝔼 i, max 0 (x i - (𝔼 j, x j) - B) ≤ δ) :
    -(ε + (B+δ)*L + δ*V) ≤ discrepancy f a x := by
  let m := 𝔼 j, x j
  let t := min T (m+B)
  let y := fun i => min (x i) t
  have hT : m ≤ T := expect_le univ_nonempty fun i _ => (hx.1 i).2
  have hm : 0 ≤ m := expect_nonneg fun i _ => (hx.1 i).1
  have ht : 0 ≤ t := le_min (hm.trans hT) (add_nonneg hm hB)
  have ht' : t ≤ T := min_le_left _ _
  have hc : (𝔼 i, (x i - y i)) ≤ δ := by
    apply le_trans _ h
    refine expect_le_expect fun i _ => ?_
    change x i - min _ (min T (m+B)) ≤ _
    rw [←min_assoc,min_eq_left (hx.1 i).2,←max_sub_sub_left,sub_self,←sub_sub]
  have hb : (𝔼 i, (t - y i)) ≤ B+δ := by
    rw [expect_sub_distrib] at hc ⊢
    rw [expect_const univ_nonempty]
    have hl : t ≤ (𝔼 i, x i) + B := min_le_right _ _
    linarith only [hc,hl]
  have hy := low_valid ht ht' hx
  have h₁ := F.clipped hy hx (fun i => min_le_left _ _)
  have h₂ := F.paid hy (constant_valid ht ht') (fun i => min_le_right _ _)
  linarith only [h₁,h₂,(abs_le.mp (F.uniform t ht ht')).1,
    mul_le_mul_of_nonneg_right hb F.loss,mul_le_mul_of_nonneg_right hc F.size]

#print axioms from_below
#print axioms from_above
end Accurate
end ErdosWoods.Comparison.Orders.Tree.Sweep
