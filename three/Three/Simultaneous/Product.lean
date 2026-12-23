import Three.Simultaneous.PairCost
import Three.Blocks.Gather

/-! # The first two Witt coordinates of the grouped product

Factoring each ordinary partial derivative separately allows the same
prime to occur in two or three of the input factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset Grouped ErdosWoods.Three.Witt

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {L : Size R} {E : Tests R}
variable {w : Slot → ℕ} {X : Slot → WittVector p R}

def Q (w : Slot → ℕ) (X : Slot → WittVector p R) := ∏ i, (X i)^(w i)
def cofactor (w : Slot → ℕ) (X : Slot → WittVector p R) (j : Slot) :=
  monomial (remove w j) (fun i => lo (X i))

theorem cofactor_size (h : ∀ i, PairCost L 1 (X i))
    (pos : ∀ i, 1 ≤ w i) (budget : (∑ i, w i) ≤ 30) (j : Slot) :
    L.le 29 (cofactor w X j) := by
  have e : (∑ i, remove w j i) + 1 = ∑ i, w i := by
    conv_lhs => rhs; rw [show 1 = ∑ i : Slot, if j = i then (1:ℕ) else 0 by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => Nat.sub_add_cancel ?_
    split <;> [exact pos _; exact Nat.zero_le _]
  unfold cofactor Blocks.monomial
  apply L.mono (L.prod (b:=remove w j) ?_) (by omega)
  exact fun i _ => by simpa only [mul_one] using L.pow (h i).low (remove w j i)

theorem low_decompose (pos : 1 ≤ w 0) (X : Slot → WittVector p R) :
    lo (Q w X) = cofactor w X 0 * lo (X 0) := by
  simp only [Q,map_mul,map_pow,cofactor,monomial,remove,Fin.prod_univ_three]
  simp only [show (0:Slot) ≠ 1 by decide,show (0:Slot) ≠ 2 by decide,↓reduceIte,Nat.sub_zero]
  have h := congrArg (fun n : ℕ => lo (X 0)^n) (Nat.sub_add_cancel pos)
  rw [pow_succ] at h
  rw [← h]
  ring

variable [CharP R p]

theorem Q_size (h : ∀ i, PairCost L 1 (X i)) (budget : (∑ i, w i) ≤ 30) :
    PairCost L 30 (Q w X) := by
  apply PairCost.mono (a:=∑ i, w i) _ budget
  exact PairCost.prod fun i _ => by simpa only [mul_one] using (h i).pow (w i)

theorem high_decompose (w : Slot → ℕ) (X : Slot → WittVector p R) :
    hi (Q w X) = ∑ i, cofactor w X i ^ p * ((w i:R)*hi (X i)) := by
  simp only [Q,Fin.sum_univ_three,cofactor,monomial,Fin.prod_univ_three,remove]
  simp only [hi_mul,hi_pow,map_mul,map_pow,mul_pow,← pow_mul]
  norm_num
  simp only [Nat.mul_comm p]
  ring

theorem Q_ready (h : ∀ i, PairCost E.deg 1 (X i))
    (pieces : ∀ j, Pieces E (p*29) p (cofactor w X j ^ p)) :
    Ready E (lo (Q w X)) 30 35 (Q w X) := by
  refine ⟨(Reserve.self E _ 30).mono (by decide) le_rfl,?_⟩
  rw [high_decompose]
  apply Reserve.sum
  intro i _
  have hi := E.deg.mul (E.deg.nat (w i)) (h i).high
  exact Reserve.lift (((pieces i).mul (.small hi)).mono (by omega) (by omega))

#print axioms Q_ready
end ErdosWoods.Three.Simultaneous
