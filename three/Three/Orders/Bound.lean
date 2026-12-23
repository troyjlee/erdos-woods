import Three.Orders.Operator

/-! # Degree with weights one and p -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p q b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

/-- Maximum of the X degrees shifted by p times the Y index. -/
def Bound (p h : ℕ) (P : K[X][Y]) : Prop :=
  ∀ i, P.coeff i ≠ 0 → (P.coeff i).natDegree + p*i ≤ h

namespace Bound

theorem zero (p h : ℕ) : Bound p h (0:K[X][Y]) := by simp [Bound]

theorem mono (hp : Bound p h P) {k : ℕ} (le : h ≤ k) : Bound p k P :=
  fun i hi => (hp i hi).trans le

theorem add (hp : Bound p h P) (hq : Bound p h Q) : Bound p h (P+Q) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases a : P.coeff i = 0
  · rw [a,zero_add] at hi ⊢
    exact hq i hi
  by_cases b : Q.coeff i = 0
  · rw [b,add_zero]; exact hp i a
  have := hp i a
  have := hq i b
  have := natDegree_add_le (P.coeff i) (Q.coeff i)
  omega

theorem neg (hp : Bound p h P) : Bound p h (-P) := by
  intro i hi
  rw [coeff_neg,neg_ne_zero] at hi
  rw [coeff_neg,natDegree_neg]
  exact hp i hi

theorem sub (hp : Bound p h P) (hq : Bound p h Q) : Bound p h (P-Q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem scale (hp : Bound p h P) (a : K[X]) : Bound p (h+a.natDegree) (C a * P) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have e := hp i (right_ne_zero_of_mul hi)
  have s := natDegree_mul_le (p:=a) (q:=P.coeff i)
  omega

theorem scalar (hp : Bound p h P) (a : K) : Bound p h (CC a * P) := by
  simpa only [natDegree_C,add_zero] using hp.scale (C a)

theorem divide {x : K} (hp : Bound p h (C (X-C x)*P)) : Bound p (h-1) P := by
  intro i hi
  have t := hp i
  rw [coeff_C_mul] at t
  have e := t (mul_ne_zero (X_sub_C_ne_zero x) hi)
  rw [natDegree_mul (X_sub_C_ne_zero x) hi,natDegree_X_sub_C] at e
  omega

theorem total (hp : Bound p h P) (ne : P ≠ 0) :
    P.leadingCoeff.natDegree + p*P.natDegree ≤ h := by
  simpa only [coeff_natDegree] using hp P.natDegree (by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ne)

private theorem difference {a b : K[X]} {d : ℕ} (nz : a-b ≠ 0)
    (ha : a ≠ 0 → a.natDegree+d ≤ h) (hb : b ≠ 0 → b.natDegree+d ≤ h) :
    (a-b).natDegree + d ≤ h := by
  by_cases u : a = 0
  · rw [u,zero_sub,neg_ne_zero] at nz
    rw [u,zero_sub,natDegree_neg]
    exact hb nz
  by_cases v : b = 0
  · rw [v,sub_zero]; exact ha u
  have := natDegree_sub_le a b
  have := ha u
  have := hb v
  omega

theorem differential (pq : p ≤ q) (hp : Bound q h P) (pp : 0 < p) (hf : f.natDegree ≤ 3) :
    Bound q (h+2) (step p f P) := by
  intro i hi
  rw [step_coeff] at hi ⊢
  have e := natDegree_mul_le (p:=f)
    (q:=derivative (P.coeff i) - X^(p-1) * (P.coeff (i+1)*(i+1:K[X])))
  have sub := right_ne_zero_of_mul hi
  have d : (derivative (P.coeff i) - X^(p-1) * (P.coeff (i+1)*(i+1:K[X]))).natDegree +
      (q*i + 1) ≤ h := by
    apply difference sub
    · intro v
      have pos : (P.coeff i).natDegree ≠ 0 := fun l => v (derivative_of_natDegree_zero l)
      have nz : P.coeff i ≠ 0 := fun l => v (by rw [l,derivative_zero])
      have := hp i nz
      have := natDegree_derivative_lt pos
      omega
    intro v
    have t := hp (i+1) (left_ne_zero_of_mul (right_ne_zero_of_mul v))
    rw [Nat.mul_add,mul_one] at t
    have l := natDegree_mul_le (p:=(X:K[X])^(p-1)) (q:=P.coeff (i+1)*(i+1:K[X]))
    have r := natDegree_mul_le (p:=P.coeff (i+1)) (q:=(i+1:K[X]))
    rw [natDegree_X_pow] at l
    have ea : (i+1:K[X]).natDegree = 0 := by
      rw [← Nat.cast_succ,← map_natCast (C : K →+* K[X]),natDegree_C]
    rw [ea] at r
    omega
  omega

end Bound
#print axioms Bound.differential
end ErdosWoods.Three.Orders
