import Three.Orders.Affine

/-!
# Auxiliary polynomial at the three roots

This proves Lemma 4 and the representation in (3) of justin,
Hexagon 2612.05329v1. The polynomial works over every field
of characteristic p, at any specified point outside the roots.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

open Finset

theorem Expansion.mem {A B : K[X][Y]} {d : ℕ} (exp : Expansion p h d A B P)
    {I : Ideal K[X][Y]} (ha : A ∈ I) (hb : B ∈ I) : P ∈ I^d := by
  obtain ⟨T,_,e⟩ := exp
  rw [e]
  apply Ideal.sum_mem
  intro i hi
  rw [mul_assoc]
  apply Ideal.mul_mem_left
  have u := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha (d-i)) (Ideal.pow_mem_pow hb i)
  rwa [← Ideal.IsTwoSided.pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))] at u

namespace Cubic
variable [Fact p.Prime]

def shiftZ (p : ℕ) [Fact p.Prime] (t : ℤ) := -Carry.quotient p (X-C t)

theorem shiftZ_eq (p : ℕ) [Fact p.Prime] (t : ℤ) :
    C (p:ℤ)*shiftZ p t = (X-C t)^p+C t-X^p := by
  rw [shiftZ,mul_neg,← Carry.quotient_eq,sub_comp,X_comp,C_comp]
  ring

/-- The two generators of I_t before taking its 500th power. -/
def atRoot (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (t : ℤ) :
    Ideal K[X][Y] :=
  Ideal.span {C ((X-C (t:K))^p), Y-C ((shiftZ p t).map (Int.castRingHom K))}

theorem product_coord [CharP K p] {t : ℤ} {z : ℤ[X]} (e : form ℤ = (X-C t)*z) :
    second K p =
      C ((z.map (Int.castRingHom K))^p) * (Y-C ((shiftZ p t).map (Int.castRingHom K))) +
      C ((X-C (t:K))^p) *
        (C ((derivative (z.map (Int.castRingHom K)))^p)*Y+C (Carry.c K p z)) := by
  have u : form K = (X-C (t:K))*z.map (Int.castRingHom K) := by
    rw [← form_map,e,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
        Polynomial.map_C,Int.coe_castRingHom]
  rw [second,u,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
    add_pow_char,mul_pow,carry,e,Carry.product,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Int.coe_castRingHom,shiftZ,Polynomial.map_neg]
  simp only [Carry.c,map_add,map_mul,map_neg]
  ring

theorem at_root [CharP K p] {t : ℤ} (root : t ∈ ({0,1,-1} : Set ℤ)) :
    first K p ∈ atRoot K p t ∧ second K p ∈ atRoot K p t := by
  have hz : (form ℤ).IsRoot t := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at root
    rcases root with rfl|rfl|rfl <;> simp [IsRoot, form]
  obtain ⟨z,e⟩ := dvd_iff_isRoot.mpr hz
  have left : C ((X-C (t:K))^p) ∈ atRoot K p t := Ideal.subset_span (by simp)
  have right : Y-C ((shiftZ p t).map (Int.castRingHom K)) ∈ atRoot K p t :=
    Ideal.subset_span (by simp)
  constructor
  · rw [first,← form_map,e,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_C,Int.coe_castRingHom,mul_pow,map_mul]
    exact Ideal.mul_mem_right _ _ left
  rw [product_coord e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ right) (Ideal.mul_mem_right _ _ left)

def Vanishes (p d : ℕ) [Fact p.Prime] (A : K[X][Y]) : Prop :=
  ∀ t ∈ ({0,1,-1} : Set ℤ), A ∈ (atRoot K p t)^d

theorem roots_of_expansion [CharP K p] {d : ℕ}
    (exp : Expansion p h d (first K p) (second K p) P) :
    Vanishes p d P := by
  intro r hr
  obtain ⟨a,b⟩ := at_root (K:=K) (p:=p) hr
  exact exp.mem a b

/-- A normalized polynomial satisfying all three ideal conditions and a
simultaneous representation with controlled multipliers. -/
theorem three_roots [CharP K p] (hp : 866 < p) {x : K} (hx : x ≠ 0)
    (h1 : x ≠ 1) (hm : x ≠ -1) :
    ∃ A : K[X][Y], A.natDegree ≤ 866 ∧ Bound p (250387*p/289 + 866) A ∧
      atX x A = 1 ∧ Vanishes p 500 A ∧
      Expansion p (2598*p) 500 (first K p) (second K p) A := by
  have v : (form K).eval x ≠ 0 := by
    rw [form,eval_sub,eval_pow,eval_X,show x^3-x = x*(x-1)*(x- -1) by ring]
    exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr hm)
  obtain ⟨A,le,t,z,exp⟩ := bounded hp v
  exact ⟨A,le,t,z,roots_of_expansion (d:=500) exp,exp⟩

end Cubic
#print axioms Cubic.three_roots
end ErdosWoods.Three.Orders
