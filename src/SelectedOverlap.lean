import SelectedHaar
import Grid.Comparison.SixFinite
import OrdersColumns

/-!
# Actual column orders and the rational overlap formula

Frequency intervals are half-open, with endpoints stored in twentieths.
The order at z is the sum of their indicator functions with the listed
integer multiplicities. The product of two orders integrates to the exact
entry of the finite overlap calculation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open Real Set ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Four.Spectral.Contacts

def cell (I : Segment) (z : ℝ) : ℕ :=
  if z ∈ Ico ((I.A:ℝ)/20) ((I.B:ℝ)/20) then I.order else 0

def order (s : Size) (b : Bool) (z : ℝ) : ℕ :=
  ((column s (power b)).map fun I => cell I z).sum

theorem pow_mem (b : Bool) : power b = 1 ∨ power b = 5 := by cases b <;> decide

theorem order_real (s : Size) (b : Bool) (z : ℝ) :
    (order s b z:ℝ) = ((column s (power b)).map fun I => (cell I z:ℝ)).sum := by
  unfold order
  induction column s (power b) with
  | nil => simp
  | cons a l ih => simp [ih]

theorem order_zero {s : Size} (b : Bool) {z : ℝ} (hz : (limit s:ℝ) ≤ z) :
    order s b z = 0 := by
  have eq (I : Segment) (hi : I ∈ column s (power b)) : cell I z = 0 := by
    have h : (I.B:ℝ) ≤ 20*(limit s:ℝ) := by
      exact_mod_cast ((column_check s (pow_mem b)).2 I hi).2.2.1
    exact ite_eq_right (fun e => by linarith [e.2])
  unfold order
  rw [List.map_congr_left eq]
  simp

variable {s : Size} {q : ℕ} {I J : Segment}

theorem cell_div (J : Segment) (z : ℝ) (hq : 0 < q) :
    cell J (z / q) =
      if z ∈ Ico (((q*J.A:ℕ):ℝ)/20) (((q*J.B:ℕ):ℝ)/20) then J.order else 0 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  simp only [cell,mem_Ico,le_div_iff₀ hp,div_lt_iff₀ hp,Nat.cast_mul]
  rw [show (J.A:ℝ)/20*q=q*J.A/20 by ring,show (J.B:ℝ)/20*q=q*J.B/20 by ring]

theorem cells (I J : Segment) (z : ℝ) (hq : 0 < q) :
    (cell I z : ℝ) * cell J (z/q) =
      if z ∈ Ico (((max I.A (q*J.A):ℕ):ℝ)/20) (((min I.B (q*J.B):ℕ):ℝ)/20)
        then (I.order:ℝ)*J.order else 0 := by
  rw [cell_div J z hq]
  simp only [cell,Nat.cast_max,Nat.cast_min,
    ← max_div_div_right (by norm_num : (0:ℝ) ≤ 20),← min_div_div_right (by norm_num : (0:ℝ) ≤ 20),
    ← Ico_inter_Ico,mem_inter_iff]
  by_cases a : z ∈ Ico ((I.A:ℝ)/20) ((I.B:ℝ)/20) <;>
    by_cases b : z ∈ Ico (((q*J.A:ℕ):ℝ)/20) (((q*J.B:ℕ):ℝ)/20) <;>
    simp only [a,b,ite_false,ite_true,and_false,false_and,true_and,Nat.cast_zero,mul_zero,zero_mul]

theorem cells_total {B : ℕ} (hB : limit s ≤ B) (hqB : q ≤ B) (hq : 0 < q)
    (hi : I.Good s) (hj : J.Good s) :
    Total q B (fun z => (cell I z:ℝ) * cell J (z/q)) (weighted q I J : ℝ) := by
  let u := max I.A (q*J.A)
  let v := min I.B (q*J.B)
  have lo : q * 20 ≤ u := (Nat.mul_le_mul_left q hj.1).trans (le_max_right _ _)
  have high : v ≤ 20*B := (min_le_left _ _).trans (hi.2.2.1.trans (Nat.mul_le_mul_left _ hB))
  have hu : (q:ℝ) ≤ (u:ℝ)/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20)]
    exact_mod_cast lo
  have hv : (v:ℝ)/20 ≤ (B:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm]
    exact_mod_cast high
  have charge := Total.pulse (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hqB) hu hv
    ((I.order:ℝ)*J.order)
  simp_rw [cells I J _ hq]
  have eq : (weighted q I J:ℝ) =
      if (u:ℝ)/20 < (v:ℝ)/20 then
        (I.order:ℝ)*J.order * (1 / ((u:ℝ)/20) - 1 / ((v:ℝ)/20)) else 0 := by
    simp only [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<20),Nat.cast_lt]
    change ((((I.order*J.order:ℕ):ℚ) * (if u < v then 20/(u:ℚ) - 20/(v:ℚ) else 0):ℚ):ℝ) = _
    split <;> push_cast <;> simp [div_div_eq_mul_div]
  rw [eq]
  exact charge

theorem overlap_total (s : Size) (b c : Bool) {B : ℕ} (hB : limit s ≤ B)
    (hqB : q ≤ B) (hq : 0 < q) :
    Total q B (fun z => (order s b z:ℝ) * order s c (z/q)) (T s (power b) (power c) q : ℝ) := by
  rw [double_sum s _ _ _ (pow_mem c),rat_sum]
  simp_rw [order_real,← List.sum_map_mul_right]
  refine Total.list _ (fun I z => (cell I z:ℝ) *
    ((column s (power c)).map fun J => (cell J (z/q):ℝ)).sum) _ ?_
  intro I hi
  rw [rat_sum]
  simp_rw [← List.sum_map_mul_left]
  refine Total.list _ (fun J z => (cell I z:ℝ)*(cell J (z/q):ℝ)) _ ?_
  exact fun J hj => cells_total hB hqB hq ((column_check s (pow_mem b)).2 I hi)
    ((column_check s (pow_mem c)).2 J hj)

#print axioms overlap_total
end ErdosWoods.Comparison.Orders.Haar
