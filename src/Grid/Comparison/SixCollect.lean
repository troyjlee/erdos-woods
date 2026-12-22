module

public import Grid.Comparison.SixReadings
public import Grid.Comparison.SixFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collecting local contributions

All selected Frobenius primes are included, even if they lie outside
the given block. The comparison on this set is sufficient to recover
the unrounded height estimate in each row.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset Real

def relevant (s : Size) (y : ℕ) : Finset ℕ :=
  support y ∪ (s.slots.flatMap (fun x => x.shifts.map Shift.p)).toFinset

variable {s : Size} {y p : ℕ} {j : Row} {A : Finset ℕ}

theorem relevant_prime (hp : p ∈ relevant s y) : Nat.Prime p := by
  simp only [relevant,mem_union,List.mem_toFinset,List.mem_flatMap,List.mem_map] at hp
  rcases hp with h|⟨x,hx,w,hw,rfl⟩
  · exact Nat.prime_of_mem_primeFactors h
  exact (Shift.selected hx hw).2.1

theorem support_sub (s : Size) (y : ℕ) : support y ⊆ relevant s y :=
  subset_union_left

theorem selected_mem (y : ℕ) {x : Slot} (hx : x ∈ s.slots) {w : Shift}
    (hw : w ∈ x.shifts) : w.p ∈ relevant s y := by
  apply mem_union_right
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨w,hw,rfl⟩⟩)

theorem needed_sum (hy : 0 < y) (j : Row) (sub : relevant s y ⊆ A)
    (pr : ∀ p ∈ A, Nat.Prime p) :
    ∑ p ∈ A, needed s y j p = gain s * log (Row.ratio y j).z + shared s -
      ∑ p ∈ support y, spent s y j p := by
  have h := (support_sub s y).trans sub
  unfold needed
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,log_complement hy j h pr,
    spent_sum hy h pr,sum_primeShare s A (fun _ hx _ hw => sub (selected_mem y hx hw))]

/-- A comparison of the normalized local volumes with the archimedean
height, denominator corrections, and two quadratic fees. -/
def RowEstimate (s : Size) (y : ℕ) (j : Row) : Prop :=
  ∑ p ∈ relevant s y, needed s y j p ≤
    (denominator s:ℝ)*log (Row.ratio y j).b + arch s + phi s

theorem row_of_bounds (hy : 0 < y) (sub : relevant s y ⊆ A) (pr : ∀ p ∈ A, Nat.Prime p)
    (V : ℕ → ℝ) (localBound : ∀ p ∈ A, needed s y j p ≤ V p)
    (globalBound : ∑ p ∈ A, V p ≤
      (denominator s:ℝ)*log (Row.ratio y j).b + arch s + phi s) :
    RowEstimate s y j := by
  unfold RowEstimate
  rw [needed_sum hy j (Subset.refl _) (fun _ h => relevant_prime h),
      ← needed_sum hy j sub pr]
  exact (sum_le_sum localBound).trans globalBound

theorem RowEstimate.unscaled (hr : RowEstimate s y j) {cut : ℕ} (hy : Row.Ready y cut) :
    (gain s - denominator s)*log (Row.ratio y j).b ≤
    phi s + arch s - shared s + gain s / 10^10 + ∑ p ∈ support y, spent s y j p := by
  have h36 : Row.Ready y 36 := ⟨hy.1,le_trans (by decide : 3*2^36 ≤ 3*2^41) hy.1⟩
  have hd := Ratio.log_difference (Row.primitive hy.positive j) (Row.small h36 j)
  unfold RowEstimate at hr
  rw [needed_sum hy.positive j (Subset.refl _) (fun _ h => relevant_prime h)] at hr
  linarith only [hr,mul_le_mul_of_nonneg_left hd (gain_nonneg s)]

theorem spent_scaled (s : Size) (y : ℕ) (j : Row) :
    (factor:ℝ) * ∑ p ∈ support y, spent s y j p ≤
    ∑ p ∈ support y, ((Thousand.catalog s).term y p j * log p +
      refundAt y p j * ((factor:ℝ) * correction s p)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have ch := scale_local s j pr ((Row.ratio y j).exponents p)
  rw [spent,mul_add,← mul_assoc,mul_left_comm (factor:ℝ) (refundAt y p j:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right ch
    (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))) le_rfl

theorem RowEstimate.scaled (hr : RowEstimate s y j) {cut : ℕ} (hy : Row.Ready y cut) :
    (Thousand.catalog s).height * log (Row.ratio y j).b ≤
    ((Thousand.catalog s).cost:ℝ) + ∑ p ∈ support y, ((Thousand.catalog s).term y p j * log p +
      refundAt y p j * ((factor:ℝ) * correction s p)) := by
  have hlog : 0 ≤ log (Row.ratio y j).b := by linarith only [Row.tall hy j]
  refine (mul_le_mul_of_nonneg_right (height_bound s) hlog).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hr.unscaled hy) factor_pos.le).trans ?_
  rw [mul_add]
  exact add_le_add (calibrated s) (spent_scaled s y j)

theorem six_of_rows {cut : ℕ} (hy : Row.Ready y cut) (h : ∀ j, RowEstimate s y j) :
    (Thousand.catalog s).Six y :=
  ⟨fun p => factor * correction s p, fun p => mul_nonneg factor_pos.le (correction_nonneg s p),
    refunds_bound s _, fun j => (h j).scaled hy⟩

def AllRows : Prop := ∀ (s : Size) y, Row.Ready y s.cut → ∀ j, RowEstimate s y j

theorem AllRows.six (h : AllRows) : SixInput Thousand.catalog := by
  intro s y hy
  rw [(Thousand.loss_checks s).1] at hy
  exact six_of_rows hy (h s y hy)

#print axioms AllRows.six
end ErdosWoods.Comparison.Four.Spectral
