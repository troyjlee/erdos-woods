import Three.Orders.Products

/-! # Bounded linear combinations of the two generators -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Three.Orders
open Polynomial
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {p b h i : ℕ} {f : K[X]} {P Q : K[X][Y]}

open Finset

def Expansion (p h d : ℕ) (A B P : K[X][Y]) : Prop :=
  ∃ T : ℕ → K[X][Y], (∀ i, Bound p h (T i)) ∧
    P = ∑ i ∈ range (d+1), T i * A^(d-i) * B^i

namespace Expansion

variable {d : ℕ} {A B : K[X][Y]} {g : K[X]}

theorem add (a : Expansion p h d A B P) (b : Expansion p h d A B Q) :
    Expansion p h d A B (P+Q) := by
  obtain ⟨T,t,rfl⟩ := a
  obtain ⟨U,u,rfl⟩ := b
  refine ⟨fun i => T i + U i,fun i => (t i).add (u i),?_⟩
  simp only [add_mul,sum_add_distrib]

theorem single (le : i ≤ d) (t : Bound p h P) :
    Expansion p h d A B (P * A^(d-i) * B^i) := by
  refine ⟨fun j => if i = j then P else 0,fun j => ?_,?_⟩
  · dsimp only
    split
    · exact t
    · exact Bound.zero _ _
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le le))]
  · simp
  intro j _ ne
  simp [Ne.symm ne]

theorem base (t : Bound p h P) : Expansion p h d A B (A^d * P) := by
  simpa only [Nat.sub_zero,pow_zero,mul_one,mul_comm P] using
    single (A:=A) (B:=B) (Nat.zero_le d) t

theorem sum {ι : Type*} {S : Finset ι} {T : ι → K[X][Y]}
    (m : ∀ i ∈ S, Expansion p h d A B (T i)) :
    Expansion p h d A B (∑ i ∈ S, T i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨fun _ => 0,fun _ => Bound.zero _ _,by simp⟩
  | @insert i S n ih =>
    rw [sum_insert n]
    exact (m i (mem_insert_self ..)).add (ih fun j hj => m j (mem_insert_of_mem hj))

theorem term (hg : g.Monic) (t : Bound p g.natDegree B)
    (small : d ≤ b) (lim : i ≤ b) {a : K[X]} (da : a.natDegree ≤ d*g.natDegree)
    (m : g^(d-i) ∣ a) : Expansion p (b*g.natDegree) d (C g) B (C a*B^i) := by
  by_cases le : i ≤ d
  · obtain ⟨c,rfl⟩ := m
    by_cases z : c = 0
    · exact ⟨fun _ => 0,fun _ => Bound.zero _ _,by simp [z]⟩
    have dc : c.natDegree ≤ b*g.natDegree := by
      rw [natDegree_mul (hg.pow _).ne_zero z] at da
      exact (Nat.le_add_left ..).trans (da.trans (Nat.mul_le_mul_right _ small))
    rw [map_mul,map_pow,mul_comm ((C g)^(d-i))]
    exact single le (Bound.const p dc)
  have u := ((Bound.const p da).mul (t.pow (i-d)))
  rw [← Nat.add_mul,Nat.add_sub_of_le (le_of_not_ge le)] at u
  have v := single (A:=C g) (B:=B) (le_refl d) (u.mono (Nat.mul_le_mul_right _ lim))
  rwa [Nat.sub_self,pow_zero,mul_one,mul_assoc,← pow_add,Nat.sub_add_cancel
    (le_of_not_ge le)] at v

theorem assemble (hg : g.Monic) (t : Bound p g.natDegree B) (small : d ≤ b)
    (bound : Bound p (b*g.natDegree) P)
    {S : Finset ℕ} (lim : ∀ i ∈ S, i ≤ b) {a : ℕ → K[X]}
    (da : ∀ i ∈ S, (a i).natDegree ≤ d*g.natDegree)
    (m : ∀ i ∈ S, g^(d-i) ∣ a i)
    (rep : C (g^d) ∣ P - ∑ i ∈ S, C (a i)*B^i) :
    Expansion p (b*g.natDegree) d (C g) B P := by
  obtain ⟨R,eq⟩ := rep
  have v : Bound p (d*g.natDegree + b*g.natDegree) (C (g^d) * R) := by
    rw [← eq]
    exact (bound.mono (Nat.le_add_left ..)).sub (Bound.sum fun i hi =>
      (Bound.const p (da i hi)).mul ((t.pow i).mono (Nat.mul_le_mul_right _ (lim i hi))))
  have u := v.cancel (hg.pow d).ne_zero
  rw [natDegree_pow,Nat.add_sub_cancel_left] at u
  rw [sub_eq_iff_eq_add.mp eq,map_pow]
  exact (base u).add (sum fun i hi => term hg t small (lim i hi) (da i hi) (m i hi))

end Expansion
#print axioms Expansion.assemble
end ErdosWoods.Three.Orders
