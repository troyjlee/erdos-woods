import Three.Threshold.Reduction
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Ordinary degree and local orders as support inequalities -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Three.Ambient
open Finset MvPolynomial Simultaneous
open scoped Pointwise

variable {K ι : Type*} [Field K] {w v : ι → ℕ} {P : MvPolynomial ι K} {p i j : ℕ}

def cost (K : Type*) [Field K] (w : ι → ℕ) : Size (MvPolynomial ι K) where
  le n P := ∀ a ∈ P.support, Finsupp.weight w a ≤ n
  zero := by simp
  one := by simp
  neg := by intro n x h;rw [support_neg];exact h
  add := by
    classical
    intro n x y u v a h
    exact (mem_union.mp (support_add h)).elim (u a) (v a)
  mul := by
    classical
    intro n m x y u v a h
    obtain ⟨b,t,c,l,rfl⟩ := mem_add.mp (support_mul x y h)
    rw [map_add]
    exact Nat.add_le_add (u _ t) (v _ l)
  mono := fun h le a ha => (h a ha).trans le

def order (K : Type*) [Field K] (w : ι → ℕ) : Order (MvPolynomial ι K) where
  ge n P := ∀ a ∈ P.support, n ≤ Finsupp.weight w a
  trivial := by intros;exact Nat.zero_le _
  zero := by simp
  neg := by intro n x h;rw [support_neg];exact h
  add := by
    classical
    intro n x y u v a h
    exact (mem_union.mp (support_add h)).elim (u a) (v a)
  mul := by
    classical
    intro n m x y u v a h
    obtain ⟨b,t,c,l,rfl⟩ := mem_add.mp (support_mul x y h)
    rw [map_add]
    exact Nat.add_le_add (u _ t) (v _ l)
  mono := fun h le a ha => le.trans (h a ha)

theorem cost_const (w : ι → ℕ) (c : K) : (cost K w).le 0 (C c) := by
  classical
  by_cases z : c = 0
  · rw [z,map_zero];exact (cost K w).zero
  intro a ha
  simp only [support_C,z,ite_false,mem_singleton] at ha
  rw [ha,map_zero]

theorem cost_X (K : Type*) [Field K] (w : ι → ℕ) (i : ι) :
    (cost K w).le (w i) (X i) := by
  intro a h
  rw [support_X,mem_singleton] at h
  rw [h,Finsupp.weight_single,one_smul]

theorem order_X (K : Type*) [Field K] (w : ι → ℕ) (i : ι) :
    (order K w).ge (w i) (X i) := by
  intro a h
  rw [support_X,mem_singleton] at h
  rw [h,Finsupp.weight_single,one_smul]

theorem compare (K : Type*) [Field K] (le : ∀ i, v i ≤ w i*38500000) :
    Threshold.Dominated (cost K w) (cost K v) := by
  intro n A h a t
  apply le_trans _ (Nat.mul_le_mul_right 38500000 (h a t))
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [smul_eq_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le i)

variable {R : Type*} [CommRing R]

def pull (O : Order R) {S : Type*} [CommRing S] (f : S →+* R) : Order S where
  ge n A := O.ge n (f A)
  trivial _ := O.trivial _
  zero n := by rw [map_zero];exact O.zero _
  neg := by intros;rw [map_neg];apply O.neg;assumption
  add := by intros;rw [map_add];apply O.add <;> assumption
  mul := by intros;rw [map_mul];apply O.mul <;> assumption
  mono := O.mono

def allOrders {J : Type*} (O : J → Order R) : Order R where
  ge n A := ∀ j, (O j).ge n A
  trivial _ j := (O j).trivial _
  zero _ j := (O j).zero _
  neg h j := (O j).neg (h j)
  add h g j := (O j).add (h j) (g j)
  mul h g j := (O j).mul (h j) (g j)
  mono h le j := (O j).mono (h j) le

#print axioms compare
end ErdosWoods.Three.Ambient
