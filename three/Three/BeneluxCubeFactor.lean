import Three.BeneluxCubeHeight

/-!
# Smaller denominators for the cubic approximants

The two arithmetic progressions grow by less than 9(n+1)² in a step.
Through order 23 we also cancel a common divisor in all the coefficients.
All the finite divisibility checks are by kernel reduction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Cube

private theorem progression {n : ℕ} (hn : 2 ≤ n) :
    step 2 (n+1)*step 1 n ≤ 3^(2*n)*n.factorial^2 := by
  induction n,hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [step_succ 2 (n+1),step_succ 1 n,mul_mul_mul_comm,
      show 2*(n+1)=2*n+2 by omega,pow_add,Nat.factorial_succ]
    calc
      _ ≤ 3^(2*n)*n.factorial^2*(3^2*(n+1)^2) :=
        Nat.mul_le_mul ih (by nlinarith)
      _ = _ := by ring

theorem scale_sharp {n : ℕ} (hn : 2 ≤ n) : scale n ≤ 3^(n+n/2) := by
  have a : 3^(n/2)*step 2 (n+1)*step 1 n ≤ 3^(n+n/2)*(3^n*n.factorial^2) := by
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left _ (progression hn)).trans
    rw [pow_add,mul_comm 2 n,pow_mul]
    exact le_of_eq (by ring)
  have := Nat.factorial_pos n
  rw [scale,div_le_iff₀ (by positivity)]
  exact_mod_cast a

def commonFactor (n : ℕ) : ℕ :=
  if n < 24 then
    match n with
    | 4 => 105
    | 5 => 21
    | 6 => 84
    | 7 => 12
    | 8 => 1287
    | 9 => 715
    | 10 => 1716
    | 11 => 1092
    | 12 => 176358
    | 13 => 13566
    | 14 => 116280
    | 15 => 7752
    | 16 => 334305
    | 17 => 19665
    | 18 => 91770
    | 19 => 265650
    | 20 => 71645805
    | 21 => 44352165
    | 22 => 96768360
    | 23 => 4207320
    | _ => 1
  else 1

def height (n : ℕ) : ℕ := (3^(n+n/2)-1)/commonFactor n+1

private def progressionProduct (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => progressionProduct a n * (a+3*n)

private theorem pp (a n : ℕ) : progressionProduct a n = step a n := by
  induction n with
  | zero => simp [progressionProduct,step]
  | succ n ih => rw [progressionProduct,ih,step_succ]

private theorem checked :
    ∀ n : Fin 24, 0 < commonFactor n ∧
      ∀ k : Fin (n.val+1), ((n.val-k.val).factorial*k.val.factorial)*commonFactor n ∣
        3^(n.val/2)*progressionProduct (2+3*(k.val+1)) (n.val-k.val)*
          progressionProduct (1+3*(n.val-k.val)) k.val := by
  decide +kernel

theorem factor_pos (n : ℕ) : 0 < commonFactor n := by
  by_cases h : n<24
  · exact (checked ⟨n,h⟩).1
  simp [commonFactor,h]

theorem factor_divides {n k : ℕ} (hk : k≤n) :
    ((n-k).factorial*k.factorial)*commonFactor n ∣
      3^(n/2)*step (2+3*(k+1)) (n-k)*step (1+3*(n-k)) k := by
  by_cases h : n<24
  · simpa only [pp] using (checked ⟨n,h⟩).2 ⟨k,by simpa using hk⟩
  rw [show commonFactor n=1 by simp [commonFactor,h],mul_one]
  exact clear_pair hk _ _

theorem height_bound {n : ℕ} (hn : 2 ≤ n) :
    scale n ≤ (height n:ℝ) * commonFactor n := by
  apply (scale_sharp hn).trans
  have h := (Nat.div_lt_iff_lt_mul (factor_pos n)).mp
    (Nat.lt_succ_self ((3^(n+n/2)-1)/commonFactor n))
  change 3^(n+n/2)-1 < height n * commonFactor n at h
  have e : 3^(n+n/2) ≤ height n * commonFactor n := by omega
  exact_mod_cast e

theorem height_tail {n : ℕ} (hn : 24 ≤ n) : height n = 3^(n+n/2) := by
  rw [height,show commonFactor n=1 by simp [commonFactor,show ¬n<24 by omega],Nat.div_one]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

open Finset in
theorem reduced_integral (n A B : ℕ) :
    ∃ z : ℕ, scale n * aux n A B = (commonFactor n:ℝ) * z := by
  have coeff (k : ℕ) : ∃ t : ℕ, k ≤ n → scale n * weight n k = (commonFactor n:ℝ)*t := by
    by_cases e : k ≤ n
    · obtain ⟨t,ht⟩ := factor_divides e
      rw [mul_assoc ((n-k).factorial*k.factorial)] at ht
      exact ⟨t,fun _ => by rw [scale_weight_value e ht,Nat.cast_mul]⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose t ht using coeff
  refine ⟨∑ k ∈ range (n+1), t k*A^(k+1)*B^(n-k),?_⟩
  rw [aux,mul_sum,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [←mul_assoc,←mul_assoc,ht k (Nat.le_of_lt_succ (mem_range.mp hk))]
  push_cast
  ring

#print axioms reduced_integral
#print axioms factor_divides
#print axioms height_bound
end ErdosWoods.Three.Benelux.Cube
