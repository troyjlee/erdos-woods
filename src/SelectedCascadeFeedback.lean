import SelectedCascadeSolve
/-! An explicit top-left projection of the inverse on the doubled grid. -/
set_option autoImplicit false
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
variable (G : Gate D)

def inlet : Matrix (D ⊕ D) D ℂ := of (Sum.elim (fun i => G.F i) (fun i => G.Tᵀ i))

def inspect (H : Matrix (D ⊕ D) (D ⊕ D) ℂ) := H.submatrix Sum.inl id * G.inlet

def feedback (R : Matrix D D ℂ) := G.inspect (1 - G.wrap R)⁻¹

theorem drive_sub (h b c) :
    G.drive h b - G.drive h c = G.inlet *ᵥ (b - c) := by
  have hl : G.inlet *ᵥ (b - c) = Sum.elim (G.F *ᵥ (b-c)) (G.Tᵀ *ᵥ (b-c)) := by
    funext i
    cases i <;> rfl
  rw [hl,mulVec_sub,mulVec_sub]
  have hf (x y u v : D → ℂ) :
      Sum.elim x y - Sum.elim u v = Sum.elim (x-u) (y-v) := by
    funext i
    cases i <;> rfl
  rw [drive,drive,hf]
  congr 1 <;> abel

theorem run_sub (R : Matrix D D ℂ) (h b c) :
    (G.run R h b ∘ Sum.inl) - (G.run R h c ∘ Sum.inl) =
    (G.feedback R) *ᵥ (b-c) := by
  rw [feedback,inspect,← mulVec_mulVec,← G.drive_sub h,mulVec_sub]
  rfl

variable {R : Matrix D D ℂ} {h b w l : D → ℂ} {r : ℝ}

theorem gains (g : Damping R r) (s : G.Runs R h b w l) :
    G.main R h = w + G.feedback R *ᵥ (-b) := by
  have hs := G.run_sub R h 0 b
  rw [← (G.solved g).mp s,Sum.elim_comp_inl,zero_sub] at hs
  exact (sub_eq_iff_eq_add'.mp hs)

variable {E : Type} [Fintype E]

def target (B : Matrix E D ℂ) (R h) := B *ᵥ G.main R h

def quadratic (B : Matrix E D ℂ) (R) := B * G.feedback R * Bᵀ

def potential (R : Matrix D D ℂ) (h) := amount R h (G.main R h) (G.rear R h)

theorem major {B : Matrix E D ℂ} (g : Damping R r) (s : Socket R B r)
    (x : E → ℂ) (h) :
    test (G.target B R h) (G.quadratic B R) x +
      (1-r^2)/2 * size x ≤ (G.potential R h).re := by
  have hs := G.solution g h (-(Bᵀ *ᵥ x))
  have ht := hs.peak s x (G.solution g h 0)
  have e := G.run_sub R h (-(Bᵀ *ᵥ x)) 0
  rw [sub_zero,mulVec_neg] at e
  rw [sub_eq_iff_eq_add.mp e,mulVec_add,mulVec_neg] at ht
  simp only [test,target,main,quadratic,← mulVec_mulVec,potential,rear,
    dotProduct_add,dotProduct_neg,Complex.add_re,Complex.neg_re] at ht ⊢
  linarith only [ht]

#print axioms major
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
