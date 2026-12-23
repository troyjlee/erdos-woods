import Three.Orders.Cubic

/-! # Weighted degree under products, sums and division by a scalar polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

open Finset

namespace Bound

theorem const (p : ℕ) {a : K[X]} (d : a.natDegree ≤ h) : Bound p h (C a) := by
  intro i hi
  by_cases z : i = 0
  · simpa [z] using d
  simp [coeff_C,z] at hi

theorem unit (p : ℕ) : Bound p 0 (1:K[X][Y]) := by
  simpa only [map_one] using const p (K:=K) (a:=1) (le_of_eq natDegree_one)

theorem var (p : ℕ) : Bound p p (Y:K[X][Y]) := by
  intro i hi
  by_cases z : i = 1
  · simp [z]
  simp [coeff_X,Ne.symm z] at hi

theorem mul {k : ℕ} (a : Bound p h P) (d : Bound p k Q) :
    Bound p (h+k) (P*Q) := by
  intro i hi
  rw [coeff_mul] at hi ⊢
  have le (j : ℕ × ℕ) (m : j ∈ antidiagonal i)
      (ne : P.coeff j.1 * Q.coeff j.2 ≠ 0) :
      (P.coeff j.1 * Q.coeff j.2).natDegree + p*i ≤ h+k := by
    rw [← mem_antidiagonal.mp m,Nat.mul_add]
    have := a j.1 (left_ne_zero_of_mul ne)
    have := d j.2 (right_ne_zero_of_mul ne)
    have := natDegree_mul_le (p:=P.coeff j.1) (q:=Q.coeff j.2)
    omega
  obtain ⟨j,m,ne⟩ := exists_ne_zero_of_sum_ne_zero hi
  have v := le j m ne
  have u : p*i ≤ h+k := by omega
  apply (Nat.le_sub_iff_add_le u).mp
  apply natDegree_sum_le_of_forall_le
  intro t mt
  by_cases z : P.coeff t.1 * Q.coeff t.2 = 0
  · simp [z]
  exact (Nat.le_sub_iff_add_le u).mpr (le t mt z)

theorem pow (a : Bound p h P) (n : ℕ) : Bound p (n*h) (P^n) := by
  induction n with
  | zero => rw [pow_zero,zero_mul]; exact unit _
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul a

theorem sum {ι : Type*} {S : Finset ι} {A : ι → K[X][Y]}
    (t : ∀ i ∈ S, Bound p h (A i)) : Bound p h (∑ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | @insert i S m ih =>
    rw [sum_insert m]
    exact (t _ (mem_insert_self ..)).add (ih fun j hj => t j (mem_insert_of_mem hj))

theorem cancel {a : K[X]} (ha : a ≠ 0) (t : Bound p h (C a*P)) :
    Bound p (h-a.natDegree) P := by
  intro i ne
  have v := t i
  rw [coeff_C_mul] at v
  have e := v (mul_ne_zero ha ne)
  rw [natDegree_mul ha ne] at e
  omega

end Bound

theorem Cubic.second_bound (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    Bound p (p*3) (Cubic.second K p) := by
  have d := natDegree_derivative_lt (p:=Cubic.form K) (by rw [Cubic.form_deg];decide)
  rw [Cubic.form_deg] at d
  have e : ((derivative (Cubic.form K))^p).natDegree ≤ p*2 := by
    rw [natDegree_pow]; exact Nat.mul_le_mul_left p (by omega)
  apply Bound.add _ (Bound.const p (Cubic.carry_degree K p))
  exact ((Bound.const p e).mul (Bound.var p)).mono (by omega)

#print axioms Cubic.second_bound
end ErdosWoods.Three.Orders
