import Three.BeneluxCubeStep
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Finite differences at the two endpoints of the cubic integral -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cube
open Finset

noncomputable def diff (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), (n.choose j : ℝ) * ((-1:ℝ)^j / (t-3*j))

private noncomputable def den (n : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ range (n+1), (t-3*j)

private theorem recurrence (n : ℕ) (t : ℝ) :
    diff (n+1) t = diff n t - diff n (t-3) := by
  unfold diff
  rw [sum_choose_succ_mul (fun j _ => (-1:ℝ)^j / (t-3*j)) n]
  rw [sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ,Nat.cast_succ,show t-3*((j:ℝ)+1)=t-3-3*j by ring]
  ring

private theorem prod_diff (n : ℕ) (t : ℝ) (good : ∀ j : ℕ, t-3*j ≠ 0) :
    den n t * diff n t = (-3:ℝ)^n * n.factorial := by
  induction n generalizing t with
  | zero =>
    have h := good 0
    simp at h
    simp [den,diff,h]
  | succ n ih =>
    have h : ∀ j : ℕ, t-3-3*j ≠ 0 := fun j => by
      rw [show t-3-3*j=t-3*((j:ℝ)+1) by ring,←Nat.cast_succ]; exact good _
    have f : den (n+1) t = den n t * (t-3*((n:ℝ)+1)) := by
      simp only [den,prod_range_succ _ (n+1),Nat.cast_succ]
    have g : den (n+1) t = t * den n (t-3) := by
      unfold den
      rw [prod_range_succ',mul_comm]
      simp only [Nat.cast_zero,mul_zero,sub_zero,Nat.cast_succ]
      congr 1
      apply prod_congr rfl
      intro j _
      ring
    rw [recurrence,mul_sub,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    linear_combination (t-3*((n:ℝ)+1)) * ih t good - t * ih (t-3) h +
      diff n t * f - diff n (t-3) * g

theorem offset_ne (k j : ℕ) : (3*(k:ℝ)+2)-3*j ≠ 0 := by
  rw [sub_ne_zero]
  exact_mod_cast (by omega : 3*k+2 ≠ 3*j)

private theorem split_den (n k : ℕ) (hk : k ≤ n) :
    den n (3*k+2) = (step 2 (k+1):ℝ) * ((-1:ℝ)^(n-k)*step 1 (n-k)) := by
  unfold den
  rw [show n+1=k+1+(n-k) by omega,prod_range_add]
  congr 1
  · rw [←prod_range_reflect]
    simp only [step,Nat.cast_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply prod_congr rfl
    intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [Nat.cast_sub le]
    ring
  simp only [step,Nat.cast_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [←card_range (n-k),←prod_const,card_range,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  ring

theorem diff_value (n k : ℕ) (hk : k ≤ n) :
    ((-1:ℝ)^k * diff n (3*k+2)) *
      (step 2 (k+1) * (step 1 (n-k):ℝ)) = 3^n*(n.factorial:ℝ) := by
  have e := prod_diff n _ (offset_ne k)
  rw [split_den n k hk,show (-3:ℝ)^n=(-1)^n*3^n by rw [←mul_pow];norm_num] at e
  have s : (-1:ℝ)^n=(-1)^(n-k)*(-1)^k := by rw [←pow_add,Nat.sub_add_cancel hk]
  rw [s] at e
  apply mul_left_cancel₀ (show (-1:ℝ)^(n-k) ≠ 0 by exact pow_ne_zero _ (by norm_num))
  have m : (-1:ℝ)^k*(-1)^k=1 := by rw [←mul_pow];norm_num
  linear_combination (-1:ℝ)^k * e + (-1:ℝ)^(n-k)*3^n*n.factorial * m

end ErdosWoods.Three.Benelux.Cube
