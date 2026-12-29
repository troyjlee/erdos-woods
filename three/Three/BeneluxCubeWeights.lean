import Three.BeneluxCubeDiff

/-! # Positive integral approximants for the cube-root ratio -/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Cube
open Finset
noncomputable section

def scale (n : ℕ) : ℝ :=
  (3:ℝ)^(n/2) * step 2 (n+1) * step 1 n / (3^n * (n.factorial:ℝ)^2)

def weight (n k : ℕ) : ℝ := (n.choose k:ℝ) * ((-1)^k * diff n (3*k+2))

def aux (n : ℕ) (A B : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), weight n k * A^(k+1) * B^(n-k)

theorem scale_pos (n : ℕ) : 0 < scale n := by
  have := step_pos (a:=2) (by decide) (n+1)
  have := step_pos (a:=1) (by decide) n
  have := Nat.factorial_pos n
  unfold scale
  positivity

private theorem parts {n k : ℕ} (hk : k ≤ n) :
    step 2 (n+1) = step 2 (k+1)*step (2+3*(k+1)) (n-k) ∧
    step 1 n = step 1 (n-k)*step (1+3*(n-k)) k := by
  rw [←step_add,←step_add,show k+1+(n-k)=n+1 by omega,Nat.sub_add_cancel hk]
  exact ⟨rfl,rfl⟩

theorem scale_weight_value {n k z : ℕ} (hk : k ≤ n)
    (value : 3^(n/2)*step (2+3*(k+1)) (n-k)*step (1+3*(n-k)) k =
      ((n-k).factorial*k.factorial)*z) : scale n * weight n k = z := by
  let P := step (2+3*(k+1)) (n-k)
  let Q := step (1+3*(n-k)) k
  have hz : 3^(n/2)*P*Q = ((n-k).factorial*k.factorial)*z := value
  obtain ⟨h₁,h₂⟩ := parts hk
  change _ = _ * P at h₁
  change _ = _ * Q at h₂
  have fact : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have goal : 3^(n/2) * (P:ℝ) * Q * n.choose k = n.factorial * (z:ℝ) := by
    exact_mod_cast (show 3^(n/2)*P*Q*n.choose k=n.factorial*z by
      rw [hz,←Nat.choose_mul_factorial_mul_factorial hk]
      ring)
  unfold scale weight
  rw [h₁,h₂,Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  calc
    _ = (3^(n/2)*(P:ℝ)*Q*n.choose k) *
        (((-1:ℝ)^k * diff n (3*k+2)) * (step 2 (k+1) * (step 1 (n-k):ℝ))) := by ring
    _ = _ := by rw [goal,diff_value n k hk];ring

theorem scale_weight {n k : ℕ} (hk : k ≤ n) :
    ∃ z : ℕ, 0 < z ∧ scale n * weight n k = z := by
  let P := step (2+3*(k+1)) (n-k)
  let Q := step (1+3*(n-k)) k
  have pp : 0 < P := step_pos (by omega) _
  have qp : 0 < Q := step_pos (by omega) _
  obtain ⟨z,hz⟩ := clear_pair hk (2+3*(k+1)) (1+3*(n-k))
  change 3^(n/2)*P*Q = _*z at hz
  refine ⟨z,Nat.pos_of_mul_pos_left (hz ▸ (by positivity : 0 < 3^(n/2)*P*Q)),scale_weight_value hk hz⟩

theorem weight_pos {n k : ℕ} (hk : k ≤ n) : 0 < weight n k := by
  obtain ⟨z,hz,e⟩ := scale_weight hk
  exact pos_of_mul_pos_right (e.symm ▸ (by exact_mod_cast hz : 0 < (z:ℝ))) (scale_pos n).le

theorem aux_pos (n : ℕ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    0 < aux n A B := by
  apply sum_pos _ (nonempty_range_iff.mpr (by omega))
  intro k hk
  have := weight_pos (Nat.le_of_lt_succ (mem_range.mp hk))
  positivity

theorem integral_aux (n A B : ℕ) : ∃ z : ℕ, scale n * aux n A B = (z:ℝ) := by
  have coeff (k : ℕ) : ∃ t : ℕ, k ≤ n → scale n * weight n k = (t:ℝ) := by
    by_cases e : k ≤ n
    · obtain ⟨t,_,ht⟩ := scale_weight e
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose t ht using coeff
  refine ⟨∑ k ∈ range (n+1), t k*A^(k+1)*B^(n-k),?_⟩
  rw [aux,mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  rw [←mul_assoc,←mul_assoc,ht k (Nat.le_of_lt_succ (mem_range.mp hk))]
  push_cast
  rfl

end
end ErdosWoods.Three.Benelux.Cube
