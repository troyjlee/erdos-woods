import Three.Simultaneous.PairCost
import Three.Blocks.Compact

/-! # The repeated monomial in the two coordinates of the product -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open ErdosWoods.Three.Witt
variable {E : Tests R} {D : R} {m : ℕ}

variable [Fact p.Prime] {L : Size R} {A B : WittVector p R}

/-- D divides the lower coordinate, and D^p divides the upper coordinate.
The quotients cost at most d and p*d. -/
def Factor (L : Size R) (d : ℕ) (D : R) (A : WittVector p R) : Prop :=
  ∃ u v, lo A = D*u ∧ hi A = D^p*v ∧ L.le d u ∧ L.le (p*d) v

namespace Factor

theorem ready (h : Factor E.deg d D A) :
    Ready E D m (m+d) A := by
  obtain ⟨u,v,a,b,c,e⟩ := h
  constructor
  · rw [a]
    exact ((Reserve.self E D m).mul (.small c)).mono le_rfl le_rfl
  rw [b,Nat.mul_add]
  have t := (Reserve.self E D m).pow p
  rw [Nat.mul_one] at t
  exact (t.mul (.small e)).mono le_rfl le_rfl

variable [CharP R p]

theorem basic (h : PairCost L 1 A) (hn : 1 ≤ n) :
    Factor L 1 (lo A^(n-1)) (A^n) := by
  refine ⟨lo A,(n:R)*hi A,?_,?_,h.low,?_⟩
  · rw [map_pow,← pow_succ,Nat.sub_add_cancel hn]
  · rw [hi_pow,← pow_mul,← pow_mul,Nat.mul_comm p]
    ring
  exact L.mono (L.mul (L.nat n) h.high) (by omega)

theorem mul {C : R} (ha : Factor L a D A) (hb : Factor L b C B) :
    Factor L (a+b) (D*C) (A*B) := by
  obtain ⟨x,u,l,h,s,t⟩ := ha
  obtain ⟨y,v,l',h',s',t'⟩ := hb
  refine ⟨x*y,x^p*v + y^p*u,?_,?_,L.mul s s',?_⟩
  · rw [map_mul,l,l'];ring
  · rw [hi_mul,l,l',h,h',mul_pow,mul_pow,mul_pow]
    ring
  rw [Nat.mul_add]
  exact L.add (L.mul (L.pow s p) t') (L.mono (L.mul (L.pow s' p) t) (by omega))

theorem product {ι : Type*} {f : ι → WittVector p R} {u : ι → R} {s : Finset ι}
    (t : ∀ i ∈ s, Factor L 1 (u i) (f i)) :
    Factor L s.card (∏ i ∈ s, u i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [card_empty,prod_empty,prod_empty]
    exact ⟨1,0,by rw [map_one,one_mul],by rw [hi_one,mul_zero],L.one,L.zero_at _⟩
  | @insert i s u ih =>
    rw [card_insert_of_notMem u,prod_insert u,prod_insert u,add_comm s.card]
    exact (t _ (mem_insert_self ..)).mul (ih fun j h => t j (mem_insert_of_mem h))

end Factor

open Compact
variable {w : Slot → ℕ} {X : Slot → WittVector p R}

def Q (w : Slot → ℕ) (X : Slot → WittVector p R) := ∏ i, (X i)^(w i)
def repeatPart (w : Slot → ℕ) (X : Slot → WittVector p R) := ∏ i, (lo (X i))^(w i-1)

theorem repeat_size (h : ∀ i, PairCost L 1 (X i))
    (pos : ∀ i, 1 ≤ w i) (budget : (∑ i, w i) ≤ 35) :
    L.le 30 (repeatPart w X) := by
  have e : (∑ i, (w i-1)) + 5 = ∑ i, w i := by
    have v : 5 = ∑ _i : Slot, (1:ℕ) := by simp [Slot]
    conv_lhs => rhs;rw [v]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (pos i)
  apply L.mono (L.prod (b:=fun i => w i-1) ?_) (by omega)
  intro i _
  simpa only [mul_one] using L.pow (h i).low (w i-1)

variable [CharP R p]

theorem Q_size (h : ∀ i, PairCost L 1 (X i)) (budget : (∑ i, w i) ≤ 35) :
    PairCost L 35 (Q w X) := by
  apply PairCost.mono (a:=∑ i, w i) _ budget
  exact PairCost.prod fun i _ => by simpa only [mul_one] using (h i).pow (w i)

theorem Q_ready (h : ∀ i, PairCost E.deg 1 (X i)) (pos : ∀ i, 1 ≤ w i) :
    Ready E (repeatPart w X) 30 35 (Q w X) := by
  have z : Factor E.deg (univ : Finset Slot).card (repeatPart w X) (Q w X) :=
    Factor.product fun i _ => Factor.basic (h i) (pos i)
  rw [card_univ,Fintype.card_fin] at z
  exact z.ready

#print axioms Q_ready
#print axioms repeat_size
end ErdosWoods.Three.Simultaneous
