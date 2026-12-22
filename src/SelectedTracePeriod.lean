import SelectedTraceOdd

/-!
# Periodic trace and its jumps

On [n,n+1) use n modulo H. The jump is one, with a simultaneous
subtraction of H at every multiple. All sums here start at n=1 and
include the right endpoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real

def carry (H n : ℕ) := ((n % H : ℕ):ℝ)
def jump (H n : ℕ) := if H ∣ n then 1 - (H:ℝ) else (1:ℝ)

theorem carry_sub (H n : ℕ) : carry H n = n - (H:ℝ)*((n/H:ℕ):ℝ) := by
  apply eq_sub_of_add_eq
  unfold carry
  exact_mod_cast Nat.mod_add_div n H

@[simp] theorem carry_zero (H : ℕ) : carry H 0 = 0 := by simp [carry]

@[simp] theorem carry_multiple (H n : ℕ) : carry H (H*n) = 0 := by simp [carry]

theorem carry_nonneg (H n : ℕ) : 0 ≤ carry H n := Nat.cast_nonneg _

theorem jump_succ (H n : ℕ) : jump H (n+1) = carry H (n+1) - carry H n := by
  rw [jump,carry_sub,carry_sub,Nat.succ_div]
  split <;> push_cast <;> ring

theorem jump_prev {n : ℕ} (hn : 1 ≤ n) (H : ℕ) :
    jump H n = carry H n - carry H (n-1) := by
  simpa only [Nat.sub_add_cancel hn] using jump_succ H (n-1)

theorem rows_delta (N : ℕ) (f : ℕ → ℝ) :
    rows N (fun n => f n - f (n-1)) = f N - f 0 := by
  simpa only [rows,Nat.add_sub_cancel] using sum_range_sub f N

theorem jump_total (H n : ℕ) : rows (H*n) (jump H) = 0 := by
  refine (rows_congr fun j hj _ => jump_prev hj H).trans ?_
  rw [rows_delta,carry_zero,carry_multiple,sub_zero]

theorem abel (N : ℕ) (f g : ℕ → ℝ) :
    rows N (fun n => (f n - f (n-1)) * g n) =
    rows N (fun n => f n * (g n - g (n+1))) + f N * g (N+1) - f 0 * g 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [rows_succ,rows_succ,ih,Nat.add_sub_cancel]
    ring

theorem carry_abel (H N : ℕ) (g : ℕ → ℝ) :
    rows (H*N) (fun n => jump H n * g n) =
      rows (H*N) (fun n => carry H n * (g n - g (n+1))) := by
  refine (rows_congr (g:=fun n => (carry H n - carry H (n-1)) * g n)
    fun n hn _ => by rw [jump_prev hn]).trans ?_
  rw [abel,carry_multiple,carry_zero,zero_mul,zero_mul,add_zero,sub_zero]

theorem rows_swap (M N : ℕ) (f : ℕ → ℕ → ℝ) :
    rows M (fun m => rows N (f m)) = rows N (fun n => rows M (fun m => f m n)) :=
  sum_comm

theorem rows_le {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → n ≤ N → f n ≤ g n) : rows N f ≤ rows N g :=
  sum_le_sum fun _ hn => h _ (Nat.succ_pos _) (mem_range.mp hn)

theorem rows_abs (N : ℕ) (f : ℕ → ℝ) :
    |rows N f| ≤ rows N (fun n => |f n|) := Finset.abs_sum_le_sum_abs ..

theorem rows_translate (M N : ℕ) (f : ℕ → ℝ) :
    rows (M+N) f = rows M f + rows N (fun n => f (M+n)) :=
  sum_range_add (fun n => f (n+1)) M N

theorem rows_tail {M N : ℕ} (h : M ≤ N) (f : ℕ → ℝ) :
    rows N f - rows M f = rows (N-M) (fun n => f (M+n)) := by
  have e := rows_translate M (N-M) f
  rw [Nat.add_sub_of_le h] at e
  rw [e,add_sub_cancel_left]

variable {H : ℕ} [NeZero H]

theorem carry_lt (H n : ℕ) [NeZero H] : carry H n < H := by
  unfold carry
  exact_mod_cast Nat.mod_lt n (NeZero.pos H)

omit [NeZero H] in
theorem cast_eq_zero (n : ℕ) : (n:ZMod H) = 0 ↔ H ∣ n := by
  simpa only [ZMod.val_natCast,Nat.dvd_iff_mod_eq_zero] using
    (ZMod.val_eq_zero (n:ZMod H)).symm

omit [NeZero H] in
theorem frac_nat (n : ℕ) : frac (n:ZMod H) = carry H n / H := by
  rw [frac,ZMod.val_natCast,carry]

theorem gap_nat {n : ℕ} (h : ¬H ∣ n) :
    H * oddWeight (n:ZMod H) = H - 2 * carry H n := by
  rw [oddWeight_eq (mt (cast_eq_zero n).mp h),Pairs.gap,frac_nat]
  field_simp [NeZero.ne (H:ℝ)]

theorem rows_mult (H : ℕ) [NeZero H] (N : ℕ) (g : ℕ → ℝ) :
    rows N (fun n => if H ∣ n then g n else 0) =
      rows (N/H) (fun n => g (H*n)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [rows_succ,ih,Nat.succ_div]
    split
    next h =>
      rw [rows_succ,← Nat.succ_div (a:=N) (b:=H) |>.trans
        (by simp [h] : N/H + (if H ∣ N+1 then 1 else 0) = N/H+1),Nat.mul_div_cancel' h]
    next h => simp

theorem rows_jump (H : ℕ) [NeZero H] (N : ℕ) (g : ℕ → ℝ) :
    rows N (fun n => jump H n * g n) =
      rows N g - H * rows (N/H) (fun n => g (H*n)) := by
  rw [← rows_mult,← rows_mul,← rows_sub]
  exact rows_congr fun n _ _ => by rw [jump]; split <;> ring

end ErdosWoods.Comparison.Orders.Trace
