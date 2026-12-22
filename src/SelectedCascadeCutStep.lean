import SelectedCascadeFeedback
/-! Switching on all edges at the next level. The added signal and its boundary discrepancy are explicit. -/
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

namespace Gate

structure Cut (G : Gate D) (R J : Matrix D D ℂ) : Prop where
  separate : Rᵀ * G.C * J = 0
  older : R * G.T * J = 0
  same : J * G.T * J = 0

variable {G : Gate D} {R J : Matrix D D ℂ}

namespace Cut
variable (c : G.Cut R J)
include c

theorem opposite : Jᵀ * G.C * R = 0 := by
  simpa only [transpose_mul,transpose_transpose,transpose_zero,G.symm,Matrix.mul_assoc] using
    congrArg transpose c.separate

theorem older' : Jᵀ * G.Tᵀ * Rᵀ = 0 := by
  simpa only [transpose_mul,transpose_zero,Matrix.mul_assoc] using congrArg transpose c.older

theorem forward (w) :
    (R+J) *ᵥ (w + G.T *ᵥ J *ᵥ w) = R *ᵥ w + J *ᵥ w := by
  rw [mulVec_add,add_mulVec,add_mulVec]
  simp only [mulVec_mulVec,← Matrix.mul_assoc,c.older,c.same,zero_mulVec,add_zero]

theorem rear {h w l} (s : G.Runs R h 0 w l) :
    Jᵀ *ᵥ l = Jᵀ *ᵥ (star h - G.C *ᵥ h) := by
  have ht := s.rear
  rw [zero_add] at ht

  calc
    _ = Jᵀ *ᵥ (star h + (G.Tᵀ *ᵥ Rᵀ *ᵥ l - G.C *ᵥ (h + R *ᵥ w))) :=
      congrArg (Jᵀ *ᵥ ·) ht
    _ = _ := by
      simp only [mulVec_add,mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,c.older',c.opposite,zero_mulVec]
      abel

theorem reverse {h w l} (s : G.Runs R h 0 w l) :
    -(Jᵀ *ᵥ (star h - G.C *ᵥ (h + J *ᵥ w))) + (R+J)ᵀ *ᵥ (l - G.C *ᵥ J *ᵥ w) =
    0 + Rᵀ *ᵥ l := by
  rw [transpose_add,add_mulVec,mulVec_sub Rᵀ,mulVec_sub Jᵀ l,c.rear s]
  simp only [mulVec_sub,mulVec_add,mulVec_mulVec,← Matrix.mul_assoc,c.separate,zero_mulVec]
  abel

theorem augmented {h w l} (s : G.Runs R h 0 w l) :
    G.Runs (R+J) h (-(Jᵀ *ᵥ (star h - G.C *ᵥ (h + J *ᵥ w))))
      (w + G.T *ᵥ J *ᵥ w) (l - G.C *ᵥ J *ᵥ w) := by
  constructor <;> rw [c.reverse s,c.forward,← add_assoc h]

  · rw [mulVec_add G.T _ (J *ᵥ w)]
    exact (congrArg (· + G.T *ᵥ J *ᵥ w) s.head).trans (by abel)
  · rw [mulVec_add G.C _ (J *ᵥ w)]
    exact (congrArg (· - G.C *ᵥ J *ᵥ w) s.rear).trans (by abel)

theorem step {r : ℝ} (a : Damping R r) (b : Damping (R+J) r) (h) :
    G.main (R+J) h = G.main R h + G.T *ᵥ J *ᵥ G.main R h +
      G.feedback (R+J) *ᵥ Jᵀ *ᵥ (star h - G.C *ᵥ (h + J *ᵥ G.main R h)) := by
  simpa only [neg_neg,main] using G.gains b (c.augmented (G.solution a h 0))

end Cut
#print axioms Cut.step
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
