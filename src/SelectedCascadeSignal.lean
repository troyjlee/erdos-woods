import SelectedCascadeStages
/-! Recover the column signals from the age at which each is first switched on. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Aged
open Gate
variable {a : D → ℝ} {A : Setup D} {R : Matrix D D ℂ} {r : ℝ}
  (g : Aged a A R) (d : Damping R r)

def signal (a : D → ℝ) (A : Setup D) (R : Matrix D D ℂ) (h i) :=
  (matC A.U *ᵥ (h + upto a R (a i) *ᵥ A.gate.main (upto a R (a i)) h)) i

def echo (a : D → ℝ) (A : Setup D) (R : Matrix D D ℂ)
    (h z : D → ℂ) (t : ℝ) :=
  A.gate.feedback (upto a R t) *ᵥ (cell a R t)ᵀ *ᵥ
    (star h - A.gate.C *ᵥ (h + cell a R t *ᵥ matC A.L *ᵥ z))

include g d

theorem signal_eq (h i) :
    A.gate.main (upto a R (a i)) h i =
      (matC A.L *ᵥ signal a A R h) i := by
  rw [g.top d h le_rfl,A.gate_T,←mulVec_mulVec]
  apply g.lower.apply
  intro j hij
  unfold signal
  rw [←hij]

theorem through (h t) :
    cell a R t *ᵥ A.gate.main (early a R t) h =
      cell a R t *ᵥ matC A.L *ᵥ signal a A R h := by
  funext i
  apply sum_congr rfl
  intro j _
  by_cases he : cell a R t i j = 0
  · simp [he]
  have h' : a i = t := (cut_ne he).1
  rw [← h',g.before (cut_ne he).2,g.signal_eq d]

theorem step (h t) :
    A.gate.main (upto a R t) h = A.gate.main (early a R t) h +
      A.gate.T *ᵥ cell a R t *ᵥ matC A.L *ᵥ signal a A R h +
      echo a A R h (signal a A R h) t := by
  have hd : Damping (upto a R t) r := cut_damp d _
  rw [split_at] at hd
  have e := (g.split t).step (cut_damp d _) hd h
  rw [←split_at,g.through d] at e
  exact e

theorem propagate (h i) :
    (upto a R (a i) *ᵥ A.gate.main (upto a R (a i)) h) i =
    (cell a R (a i) *ᵥ
      (matC A.L *ᵥ signal a A R h + echo a A R h (signal a A R h) (a i))) i := by
  rw [g.step d, split_at, add_mulVec, Pi.add_apply]
  have Hz (x) : (early a R (a i) *ᵥ x) i = 0 := by
    simp [mulVec,dotProduct,early,cut]
  rw [Hz,zero_add,mulVec_add,mulVec_add,g.through d,mulVec_add]
  simp only [mulVec_mulVec,← Matrix.mul_assoc,(g.split (a i)).same,zero_mul,zero_mulVec,add_zero]

theorem recurrence (x i) :
    signal a A R (A.enter x) i = x i + (matC A.U *ᵥ cell a R (a i) *ᵥ
      (matC A.L *ᵥ signal a A R (A.enter x) +
        echo a A R (A.enter x) (signal a A R (A.enter x)) (a i))) i := by
  unfold signal
  rw [mulVec_add,Pi.add_apply,A.enter_eq]
  congr 1
  apply g.upper.apply
  intro j hij
  rw [hij]
  exact g.propagate d _ _

end Aged
#print axioms Aged.recurrence
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
