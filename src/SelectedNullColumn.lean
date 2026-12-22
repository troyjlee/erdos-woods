import SelectedNullDirect

/-!
# The exact rectangular and contact terms of a mesh column
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.vonMangoldt

variable {f : ℕ → ℝ} {n N : ℕ} (k : Mode)

theorem jump_span (h0 : f 0 = 0) (hN : f N = 0) (F : ℕ → ℝ) :
    rows N (fun m => jumpAt f m * F m) =
      rows N (fun m => f m * (F m - F (m+1))) := by
  unfold jumpAt
  rw [abel,hN,h0,zero_mul,zero_mul,add_zero,sub_zero]

theorem jump_mass (h0 : f 0 = 0) (hN : f N = 0) :
    rows N (fun m => jumpAt f m / m) = mass N f := by
  simpa only [mul_one_div,thick,mass] using jump_span h0 hN (fun n => 1/n)

theorem jump_length (h0 : f 0 = 0) (hN : f N = 0) :
    rows N (fun m => jumpAt f m * log m) = -length N f := by
  rw [jump_span h0 hN (fun m => log m),length]
  simp only [rows,← sum_neg_distrib,← mul_neg,neg_sub]

theorem low_extend {n : ℕ} (h0 : f 0 = 0) (hn : n ≤ N) :
    rows N (fun q => Λ q * k.char q * f (n/q)) = low k f n := by
  rw [low]
  conv_rhs => arg 1;rw [← min_eq_right hn]
  rw [← rows_cut]
  refine rows_congr fun q _ _ => ?_
  split
  · rfl
  next h => rw [Nat.div_eq_of_lt (lt_of_not_ge h),h0,mul_zero]

theorem low_sum (h0 : f 0 = 0) (g : ℕ → ℝ) :
    contact k N g f = rows N (fun n => g n * low k f n * thick n) := by
  simp only [contact,pair,← rows_mul]
  rw [rows_swap]
  refine rows_congr fun n _ hn => ?_
  rw [← low_extend k h0 hn,← rows_mul]
  simp only [rows,sum_mul]
  exact sum_congr rfl fun q _ => by ring

theorem raw_step (h0 : f 0 = 0) (hN : f N = 0) (n : ℕ) :
    raw k N f n (n+1:ℕ) - raw k N f n n =
      2*rows N (fun m => f m * unitCost (kernel k) m n) +
      (k.disc*f n - low k f n + k.pole * length N f) * thick n +
      k.pole * mass N f * (log (n+1:ℕ) - log n) := by
  have h (z : ℝ) :
      rows N (fun m => -2*jumpAt f m * kernel k (1/m) (1/z)) =
      (-2) * rows N (fun m => f m *
        (kernel k (1/m) (1/z) - kernel k (1/↑(m+1:ℕ)) (1/z))) := by
    rw [← jump_span h0 hN (fun m => kernel k (1/m) (1/z)),← rows_mul]
    exact rows_congr fun m _ _ => by ring
  have e : rows N (fun m => f m * unitCost (kernel k) m n) =
      rows N (fun m => f m *
        (kernel k (1/m) (1/n) - kernel k (1/↑(m+1:ℕ)) (1/n))) -
      rows N (fun m => f m *
        (kernel k (1/m) (1/↑(n+1:ℕ)) - kernel k (1/↑(m+1:ℕ)) (1/↑(n+1:ℕ)))) := by
    rw [← rows_sub]
    exact rows_congr fun m _ _ => by unfold unitCost rect;ring
  rw [raw,raw,h,h,e,thick]
  ring

theorem raw_sum (h0 : f 0 = 0) (hN : f N = 0) (g : ℕ → ℝ) :
    cross k N f g =
      rows N (fun n => g n * (raw k N f n (n+1:ℕ) - raw k N f n n)) -
      contact k N f g := by
  have h : arch k N f g = rows N (fun n =>
      g n * rows N (fun m => f m * unitCost (kernel k) m n)) := by
    rw [arch,rows_swap]
    refine rows_congr fun n _ _ => ?_
    rw [← rows_mul]
    exact rows_congr fun m _ _ => by ring
  rw [cross,h,low_sum k h0]
  congr 1
  rw [mul_comm (length N g) (mass N f),pair]
  conv_lhs =>
    arg 1;arg 2;arg 2
    arg 1;arg 2;unfold mass
  conv_lhs =>
    arg 1;arg 2;arg 2
    arg 2;arg 2;unfold length
  rw [← rows_mul,← rows_mul,← rows_mul,← rows_mul,← rows_add,← rows_add,← rows_mul,
    ← rows_add,← rows_sub]
  refine rows_congr fun n _ _ => ?_
  rw [raw_step k h0 hN,Nat.div_one]
  ring
end ErdosWoods.Comparison.Orders.Null
