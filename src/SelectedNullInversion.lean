import SelectedNullDirichlet
import SelectedNullMertens

/-!
# Logarithmic differentiation for the odd Möbius transforms
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction

def oddChar (n : ℕ) := (chi n)^2

theorem oddChar_mul (m n : ℕ) : oddChar (m*n) = oddChar m * oddChar n := by
  rw [oddChar,chi_mul,mul_pow];rfl

theorem oddChar_even (n : ℕ) : oddChar n = if 2 ∣ n then 0 else 1 := by
  rw [oddChar,chi]
  split_ifs <;> first | omega | norm_num

theorem oddChar_rows (N : ℕ) : rows N oddChar = N - (↑(N/2:ℕ):ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [rows_succ,ih,oddChar_even,Nat.succ_div]
    split <;> push_cast <;> ring

theorem oddChar_mean : Mean oddChar (1/2) := by
  have ht : Tendsto (fun N : ℕ => residue N 2 / N) atTop (𝓝 0) := by
    refine limit_zero (const_over 1) (.of_forall fun N => ?_)
    rw [abs_div,Nat.abs_cast,abs_of_nonneg (residue_bound N 2 (by decide)).1]
    exact div_le_div_of_nonneg_right (residue_bound N 2 (by decide)).2 (Nat.cast_nonneg _)
  have h := ht.add_const (1/2)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [residue,oddChar_rows,Nat.cast_ofNat]
  field_simp
  ring

theorem pnt_odd : Mean (fun n => (Λ n - 2) * oddChar n) 0 := by
  have h := (WeakPNT_AP (q:=4) (a:=1) (by decide) (by decide) (by decide)).add
    (WeakPNT_AP (q:=4) (a:=3) (by decide) (by decide) (by decide))
  have H : Mean (fun n => Λ n * oddChar n) 1 := by
    rw [show Nat.totient 4 = 2 by decide] at h
    norm_num at h
    refine Mean.of_strict (by simp) (h.congr' (.of_forall fun N => ?_))
    rw [← add_div,cumsum,cumsum,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    unfold oddChar chi
    split_ifs <;> first | omega | ring
  have h := Tendsto.sub H (Tendsto.const_mul 2 oddChar_mean)
  norm_num at h
  refine h.congr' (.of_forall fun N => ?_)
  dsimp only
  rw [← mul_div_assoc,← sub_div,← rows_mul,← rows_sub]
  congr 1
  exact rows_congr fun n _ _ => by ring

theorem mu_sum (n : ℕ) : ∑ d ∈ n.divisors, (μ d:ℝ) = if n=1 then 1 else 0 := by
  rw [← Int.cast_sum,← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  split_ifs <;> norm_num

open ArithmeticFunction in
theorem mu_log (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d:ℝ) * Λ (n/d) = -((μ n:ℝ)*Real.log n) := by
  let D : ArithmeticFunction ℝ := ⟨fun d => (μ d:ℝ) * Real.log d,by simp⟩
  have he : D * (ζ : ArithmeticFunction ℝ) = -Λ := by
    ext d
    rw [coe_mul_zeta_apply]
    exact sum_moebius_mul_log_eq
  have e : (μ : ArithmeticFunction ℝ) * Λ = -D := by
    have h := congrArg (fun A => (μ : ArithmeticFunction ℝ) * A) he
    rw [mul_comm D,← mul_assoc,coe_moebius_mul_coe_zeta,one_mul,mul_neg] at h
    rw [h,neg_neg]
  have hh := DFunLike.congr_fun e n
  rw [mul_apply] at hh
  simpa only [intCoe_apply,ArithmeticFunction.neg_apply,Nat.sum_divisorsAntidiagonal
    (fun i j => (μ i:ℝ)*Λ j)] using! hh

def invChi (c : ℕ → ℝ) (n : ℕ) := (μ n:ℝ) * c n

theorem invChi_bound {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1) (n : ℕ) :
    |invChi c n| ≤ 1 := by
  rw [invChi,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hc n)).trans
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n))

theorem mu_conv (c : ℕ → ℝ) (hc : ∀ m n, c (m*n) = c m * c n) (h1 : c 1 = 1)
    (t : ℝ) (n : ℕ) :
    conv (invChi c) (fun m => (Λ m - t)*c m) n =
      -(invChi c n*log n) - if n=1 then t else 0 := by
  have he : conv (invChi c) (fun m => (Λ m - t)*c m) n =
      ((∑ d ∈ n.divisors, (μ d:ℝ)*Λ (n/d)) - t*(∑ d ∈ n.divisors, (μ d:ℝ)))*c n := by
    rw [conv,mul_sum,← sum_sub_distrib,sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hh := (hc d (n/d)).symm.trans (congrArg c (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1))
    rw [invChi,← hh]
    ring
  rw [he,mu_log,mu_sum,invChi]
  split
  · next hn => rw [hn,h1];ring
  ring
end ErdosWoods.Comparison.Orders.Null
