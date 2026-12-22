import SelectedNullOdd

/-!
# Truncated inversion on two sides

The two translates of a quarter step have, as their sum and
difference, the counting functions of the odd and signed characters.
Convolve each with its own inverse. The resulting functions agree
exactly with a single step below the truncation point T. On every
fixed multiple of that interval the error is uniformly o(T).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def window (c : ℕ → ℝ) (T n : ℕ) :=
  rows T (fun d => invChi c d * rows (n/d) c)

theorem window_reverse (c : ℕ → ℝ) (T n : ℕ) :
    window c T n = rows n (fun j => c j * rows (min (n/j) T) (invChi c)) := by
  have eqn {a : ℕ} (f : ℕ → ℝ) {b : ℕ} (h : b ≤ a) :
      rows b f = rows a (fun i => if i ≤ b then f i else 0) := by
    rw [rows_cut,min_eq_right h]
  unfold window
  simp_rw [show ∀ d, rows (n/d) c = _ from
    fun d => eqn c (Nat.div_le_self n d)]
  simp_rw [← rows_mul]
  rw [rows_swap]
  refine rows_congr fun j hj _ => ?_
  rw [eqn _ (min_le_right _ T)]
  refine rows_congr fun d hd hT => ?_
  simp only [le_min_iff,hT,and_true,Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le hj,
    mul_comm j, mul_ite,mul_zero]
  rw [mul_comm (invChi c d)]

theorem window_full (c : ℕ → ℝ) (hm : ∀ m n, c (m*n) = c m * c n)
    (h1 : c 1 = 1) {T n : ℕ} (hn : n ≤ T) :
    window c T n = if 0 < n then 1 else 0 := by
  have h : window c T n = window c n n := by
    rw [window_reverse,window_reverse c n]
    exact rows_congr fun j _ _ => by rw [min_eq_left ((Nat.div_le_self n j).trans hn),
      min_eq_left (Nat.div_le_self n j)]
  rw [h,window,← rows_conv]
  simp only [inv_conv c hm h1,rows,Nat.add_eq_right,sum_ite_eq',mem_range]

theorem window_tail (c : ℕ → ℝ) (A T n : ℕ) (hA : n ≤ A*T) :
    window c n n - window c T n =
      rows A (fun j => c j * (rows (n/j) (invChi c) -
        rows (min (n/j) T) (invChi c))) := by
  let f := fun j => c j * (rows (n/j) (invChi c) -
        rows (min (n/j) T) (invChi c))
  have h : window c n n - window c T n = rows n f := by
    rw [window_reverse,window_reverse,← rows_sub]
    exact rows_congr fun j _ _ => by dsimp [f];rw [min_eq_left (Nat.div_le_self _ _),mul_sub]
  rw [h]
  change rows n f = rows A f
  calc
    _ = rows (min n A) f := by
      rw [← rows_cut]
      refine rows_congr fun j hj _ => ?_
      split
      · rfl
      next h =>
        have : n / j ≤ T := by
          have := (Nat.div_mul_le_self n j).trans
            (hA.trans (Nat.mul_le_mul_right T (le_of_not_ge h)))
          rw [mul_comm j T] at this
          exact Nat.le_of_mul_le_mul_right this hj
        simp [f,min_eq_left this]
    _ = rows A f := by
      rw [min_comm,← rows_cut]
      refine rows_congr fun j hj _ => ?_
      split
      · rfl
      next h => simp [f,Nat.div_eq_of_lt (lt_of_not_ge h)]

theorem window_small {c : ℕ → ℝ} (hm : ∀ m n, c (m*n) = c m * c n)
    (h1 : c 1 = 1) (hc : ∀ n, |c n| ≤ 1) (h : Mean (invChi c) 0)
    {A : ℕ} (hA : 0 < A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ n ≤ A*T, |window c T n| ≤ ε*T := by
  let δ := ε/(4*A^2)
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨C,hC,hc'⟩ := h.sublinear hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+2*A*C)/(ε/2))
  filter_upwards [eventually_ge_atTop N] with T hT
  intro n hn
  have he' : 1+2*A*C ≤ ε/2*T := by
    rw [mul_comm (ε/2),← div_le_iff₀ (by positivity : (0:ℝ)<ε/2)]
    exact hN.le.trans (by exact_mod_cast hT)
  have bound {m : ℕ} (hm : m ≤ n) : |rows m (invChi c)| ≤ C + δ*(A*T:ℝ) :=
    (hc' m).trans (by gcongr;exact_mod_cast hm.trans hn)
  have hdiff : |window c n n - window c T n| ≤ A*(2*(C+δ*(A*T))) := by
    rw [window_tail c A T n hn]
    refine (rows_abs _ _).trans ?_
    rw [← rows_const]
    refine rows_le fun j _ _ => ?_
    rw [abs_mul,two_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc j)).trans
      ((abs_sub _ _).trans (add_le_add (bound (Nat.div_le_self _ _))
        (bound ((min_le_left _ _).trans (Nat.div_le_self _ _)))))
  have hmain : |window c n n| ≤ 1 := by
    rw [window_full _ hm h1 le_rfl];split <;> norm_num
  have hid : 2*A*δ*(A*T) = ε/2*T := by unfold δ;field_simp;ring
  have hh := abs_sub_le (window c T n) (window c n n) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hh
  linarith
end ErdosWoods.Comparison.Orders.Null
