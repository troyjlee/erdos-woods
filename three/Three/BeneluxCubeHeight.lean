import Three.BeneluxCubeWeights

/-! # Height bounds for the cubic approximants -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Cube
open Finset

private theorem step_bound (n : ℕ) :
    step 2 (n+1)*step 1 n ≤ (3*n+2)*3^(2*n)*n.factorial^2 := by
  have h : step 2 n * step 1 n ≤ 3^(2*n)*n.factorial^2 := by
    induction n with
    | zero => simp [step]
    | succ n ih =>
      rw [step_succ,step_succ,mul_mul_mul_comm,show 2*(n+1)=2*n+2 by omega,
        pow_add,Nat.factorial_succ]
      calc
        _ ≤ 3^(2*n)*n.factorial^2*(3^2*(n+1)^2) :=
          Nat.mul_le_mul ih (by nlinarith)
        _ = _ := by ring
  rw [step_succ,mul_comm (step 2 n),mul_assoc]
  rw [show 2+3*n=3*n+2 by omega,mul_assoc (3*n+2)]
  exact Nat.mul_le_mul_left _ h

private theorem exp_bound {n : ℕ} (hn : 3≤n) : 3^(n/2)*(3*n+2) ≤ 4^n := by
  have h : 3^n*(3*n+2)^2 ≤ (16:ℕ)^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ,pow_succ 16]
      calc
        _ = 3^n*(3*(3*(n+1)+2)^2) := by ring
        _ ≤ 3^n*((3*n+2)^2*16) := Nat.mul_le_mul_left _ (by nlinarith)
        _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ ih
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm n 2,pow_mul 4]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3)
    (show n/2*2 ≤ n by omega))).trans h

theorem scale_bound {n : ℕ} (hn : 3≤n) : scale n ≤ 12^n := by
  have h : 3^(n/2)*step 2 (n+1)*step 1 n ≤ 12^n*(3^n*n.factorial^2) := by
    rw [mul_assoc]
    calc
      _ ≤ 3^(n/2)*((3*n+2)*3^(2*n)*n.factorial^2) :=
        Nat.mul_le_mul_left _ (step_bound n)
      _ = 3^(n/2)*(3*n+2)*(3^(2*n)*n.factorial^2) := by ring
      _ ≤ 4^n*(3^(2*n)*n.factorial^2) := Nat.mul_le_mul_right _ (exp_bound hn)
      _ = 12^n*(3^n*n.factorial^2) := by
        rw [show (12:ℕ)=4*3 by decide,mul_pow,mul_comm 2 n,pow_mul]
        ring
  have := Nat.factorial_pos n
  rw [scale,div_le_iff₀ (by positivity)]
  exact_mod_cast h

private theorem diff_bound (n k : ℕ) : |diff n (3*k+2)| ≤ (2:ℝ)^n := by
  unfold diff
  apply (abs_sum_le_sum_abs _ _).trans
  have h : (2:ℝ)^n=∑ j ∈ range (n+1), (n.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  rw [h]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg _)]
  have a : 1 ≤ |3*(k:ℝ)+2-3*j| := by
    rcases le_or_gt j k with f|f
    · exact le_trans (by linarith only [show (j:ℝ) ≤ k by exact_mod_cast f]) (le_abs_self _)
    exact le_trans (by linarith only [show (k:ℝ)+1 ≤ j by exact_mod_cast f]) (neg_le_abs _)
  exact mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le (by norm_num) a |>.trans (by norm_num))

theorem aux_bound (n : ℕ) {A B : ℝ} (ha : 0<A) (le : A ≤ B) :
    aux n A B ≤ A*(4*B)^n := by
  have hb := ha.trans_le le
  have h : (2:ℝ)^n=∑ j ∈ range (n+1), (n.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  rw [show A*(4*B)^n = (∑ j ∈ range (n+1), (n.choose j:ℝ))*(2^n*A*B^n) by
    rw [←h,show (4:ℝ)=2*2 by norm_num,mul_pow,mul_pow];ring,aux,sum_mul]
  apply sum_le_sum
  intro k hk
  have le' := Nat.le_of_lt_succ (mem_range.mp hk)
  have w : weight n k ≤ n.choose k*(2:ℝ)^n := by
    unfold weight
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (le_abs_self _).trans
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact diff_bound n k
  calc
    _ ≤ (n.choose k*(2:ℝ)^n)*(B^k*A)*B^(n-k) := by
      rw [pow_succ]
      have := weight_pos le'
      gcongr
    _ = _ := by
      rw [show B^n=B^k*B^(n-k) by rw [←pow_add,Nat.add_sub_of_le le']]
      ring

#print axioms scale_bound
#print axioms aux_bound
end ErdosWoods.Three.Benelux.Cube
