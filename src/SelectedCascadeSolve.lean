import SelectedCascadeWrap
/-! Exact frequency-domain equations and the response to an added input. -/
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

def drive (h b : D → ℂ) :=
  Sum.elim (G.T *ᵥ h + G.F *ᵥ b) (star h + (G.Tᵀ *ᵥ b - G.C *ᵥ h))

def run (R : Matrix D D ℂ) (h b) :=
  (1 - G.wrap R)⁻¹ *ᵥ G.drive h b

def main (R : Matrix D D ℂ) (h) := G.run R h 0 ∘ Sum.inl
def rear (R : Matrix D D ℂ) (h) := G.run R h 0 ∘ Sum.inr

variable {R : Matrix D D ℂ} {r : ℝ} {h b w l : D → ℂ}

theorem runs_iff : G.Runs R h b w l ↔
    (1 - G.wrap R) *ᵥ Sum.elim w l = G.drive h b := by
  rw [sub_mulVec,one_mulVec,G.wrap_mv,Sum.elim_comp_inl,Sum.elim_comp_inr]
  have aux (x y u v a c : D → ℂ) :
      Sum.elim x y - Sum.elim u v = Sum.elim a c ↔ x-u = a ∧ y-v = c := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
    · rintro ⟨rfl,rfl⟩
      funext i
      cases i <;> rfl
  rw [drive,aux,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  constructor
  · rintro ⟨hw,hl⟩
    simp only [mulVec_add] at hw hl
    exact ⟨hw.trans (by abel),hl.trans (by abel)⟩
  · rintro ⟨hw,hl⟩
    constructor <;> simp only [mulVec_add]
    · exact hw.trans (by abel)
    · exact hl.trans (by abel)

theorem solved (g : Damping R r) : G.Runs R h b w l ↔ Sum.elim w l = G.run R h b := by
  rw [G.runs_iff]
  constructor
  · intro e
    rw [run,← e,mulVec_mulVec,nonsing_inv_mul _ (G.admissible g),one_mulVec]
  · intro e
    rw [e,run,mulVec_mulVec,mul_nonsing_inv _ (G.admissible g),one_mulVec]

theorem solution (g : Damping R r) (h b) :
    G.Runs R h b (G.run R h b ∘ Sum.inl) (G.run R h b ∘ Sum.inr) := by
  rw [G.solved g]
  funext j
  cases j <;> rfl

#print axioms solution
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
