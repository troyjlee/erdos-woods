import SelectedTraceCross

/-!
# Real archimedean trace in reciprocal coordinates

The primitive `kernel x y` is the bilinear form on intervals from 0 to
x and 0 to y. Its rectangular increment includes both the direct and
the reflected interaction, in particular the reflected diagonal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real

def entropy (x : ℝ) := x * log x

def kernel (x y : ℝ) : ℝ :=
  (-2 * G * min x y + entropy |x-y| - entropy (x+y) + 2 * entropy (min x y)) / 4

def rect (K : ℝ → ℝ → ℝ) (a b c d : ℝ) :=
  K b d - K b c - K a d + K a c

def unitCost (K : ℝ → ℝ → ℝ) (m n : ℕ) :=
  rect K (1/(m+1:ℕ)) (1/m) (1/(n+1:ℕ)) (1/n)

def arch (H N : ℕ) := rows (H*N) fun m =>
  rows (H*N) fun n => carry H m * carry H n * unitCost kernel m n

theorem kernel_symm (x y : ℝ) : kernel x y = kernel y x := by
  rw [kernel,kernel,min_comm,abs_sub_comm,add_comm x]

theorem side_low {m n : ℕ} (h : m < n) :
    side n m = -log (m+n:ℕ) - log (n-m:ℕ) + 2 * log m := by
  simp only [side,displaced,h.le,ne_of_lt h,Nat.sub_eq_zero_of_le h.le,
    Nat.cast_zero,log_zero,↓reduceIte,Nat.add_comm n m]
  ring

theorem side_diag (n : ℕ) (h : 1 ≤ n) : side n n = -log 2 := by
  simp only [side,displaced,Nat.sub_self,Nat.cast_zero,log_zero,le_refl,↓reduceIte]
  rw [← two_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  ring

theorem kernel_split_low {m n : ℕ} (hm : 1 ≤ m) (h : m < n) :
    4 * kernel (1/m) (1/n) =
      -2 * G * min (1/(m:ℝ)) (1/n) + side m n / m + side n m / n := by
  have hp : 0 < (m:ℝ) := by positivity
  have hlt : (m:ℝ) < n := by exact_mod_cast h
  have hn : 0 < (n:ℝ) := hp.trans hlt
  have hl := (one_div_lt_one_div_of_lt hp hlt).le
  have he₁ : 1/(m:ℝ) - 1/n = (n-m:ℕ) / ((m:ℝ)*n) := by
    rw [Nat.cast_sub h.le]; field_simp
  have he₂ : 1/(m:ℝ) + 1/n = (m+n:ℕ) / ((m:ℝ)*n) := by
    rw [Nat.cast_add]; field_simp; ring
  have ne₁ : ((n-m:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt h).ne'
  have ne₂ : ((m+n:ℕ):ℝ) ≠ 0 := by positivity
  rw [kernel,side_low h,side_high h,min_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl)]
  unfold entropy
  rw [he₁,he₂,log_div ne₁ (by positivity),log_div ne₂ (by positivity),
    log_mul hp.ne' hn.ne',log_div one_ne_zero hn.ne',log_one,Nat.cast_sub h.le,Nat.cast_add]
  field_simp
  ring

theorem kernel_split {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    4 * kernel (1/m) (1/n) =
      -2 * G * min (1/(m:ℝ)) (1/n) + side m n / m + side n m / n := by
  rcases lt_trichotomy m n with h|rfl|h
  · exact kernel_split_low hm h
  · rw [kernel,side_diag m hm,min_self,sub_self,abs_zero,← two_mul]
    unfold entropy
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
    ring
  rw [kernel_symm,min_comm,kernel_split_low hn h]
  ring

theorem jump_rect (H N : ℕ) (K : ℝ → ℝ → ℝ) :
    (rows (H*N) fun m => rows (H*N) fun n =>
      jump H m * jump H n * K (1/m) (1/n)) =
    (rows (H*N) fun m => rows (H*N) fun n =>
      carry H m * carry H n * unitCost K m n) := by
  have he (m : ℕ) : (rows (H*N) fun n =>
      jump H m * jump H n * K (1/m) (1/n)) =
      jump H m * (rows (H*N) fun n => jump H n * K (1/m) (1/n)) := by
    rw [← rows_mul]
    exact rows_congr fun _ _ _ => mul_assoc ..
  simp_rw [he]
  rw [carry_abel]
  refine rows_congr fun m _ _ => ?_
  rw [← rows_sub]
  simp_rw [← mul_sub]
  rw [carry_abel,← rows_mul]
  refine rows_congr fun n _ _ => ?_
  unfold unitCost rect
  ring

theorem unit_min {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    unitCost min m n = if n = m then thick m else 0 := by
  have hrev (i j : ℕ) (hi : 1 ≤ i) (h : i ≤ j) :
      1/(j:ℝ) ≤ 1/i :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  have he i (hi : 1 ≤ i) := hrev i (i+1) hi (Nat.le_succ _)
  unfold unitCost rect
  rcases lt_trichotomy m n with h|rfl|h
  · simp only [min_eq_right (hrev m n hm h.le),min_eq_right (hrev m (n+1) hm (by omega)),
      min_eq_right (hrev (m+1) n (by omega) h),
      min_eq_right (hrev (m+1) (n+1) (by omega) (by omega)),ne_of_gt h,↓reduceIte]
    ring
  · rw [min_self,min_eq_right (he m hm),min_eq_left (he m hm),min_self]
    simp [thick]
  simp only [min_eq_left (hrev n m hn h.le),min_eq_left (hrev n (m+1) hn (by omega)),
    min_eq_left (hrev (n+1) m (by omega) h),
    min_eq_left (hrev (n+1) (m+1) (by omega) (by omega)),ne_of_lt h,↓reduceIte]
  ring

theorem jump_min (H N : ℕ) :
    (rows (H*N) fun m => rows (H*N) fun n =>
      jump H m * jump H n * min (1/(m:ℝ)) (1/n)) = squares H N := by
  rw [jump_rect]
  refine rows_congr fun m hm hm' => ?_
  refine (rows_congr (g:=fun n => if n=m then carry H m * carry H n * thick m else 0)
    fun n hn _ => by rw [unit_min hm hn];split <;> simp).trans ?_
  rw [select_one hm hm',pow_two]

end ErdosWoods.Comparison.Orders.Trace
