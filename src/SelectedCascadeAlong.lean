import SelectedCascadeCutStep
/-! Simultaneous scalar decompositions of a gate, by age or by sector. -/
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

variable {I : Type} {v : D → I}

def Along (v : D → I) (M : Matrix D D ℂ) : Prop :=
  ∀ i j, M i j ≠ 0 → v i = v j

namespace Along
variable {M N : Matrix D D ℂ}

omit [Fintype D] in
theorem trans (h : Along v M) : Along v Mᵀ := fun i j hij => (h j i hij).symm

theorem product {a b} (h : (M*N) a b ≠ 0) :
    ∃ c, M a c ≠ 0 ∧ N c b ≠ 0 := by
  rw [mul_apply] at h
  obtain ⟨i,_,hh⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,mul_ne_zero_iff.mp hh⟩

theorem mul (h : Along v M) (g : Along v N) : Along v (M*N) := by
  intro i j hij
  obtain ⟨c,hc,gc⟩ := product hij
  exact (h i c hc).trans (g c j gc)

theorem apply {x y : D → ℂ} (h : Along v M) {i}
    (g : ∀ j, v i = v j → x j = y j) : (M *ᵥ x) i = (M *ᵥ y) i := by
  simp only [mulVec,dotProduct]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : M i j = 0
  · simp [e]
  rw [g j (h i j e)]

theorem inv (h : Along v M) (hn : IsUnit M.det) : Along v M⁻¹ := by
  intro i j hne
  let a := diagonal (fun k => if v i = v k then (1:ℂ) else 0)
  have ha : M * a = a * M := by
    ext k l
    dsimp [a]
    rw [mul_diagonal,diagonal_mul]
    by_cases e : M k l = 0
    · simp [e]
    rw [h k l e,mul_comm]
  have hb : M⁻¹ * a = a * M⁻¹ := by
    have he := congrArg (fun x => M⁻¹ * x * M⁻¹) ha
    rw [← Matrix.mul_assoc,nonsing_inv_mul _ hn,one_mul,Matrix.mul_assoc,
      Matrix.mul_assoc a,mul_nonsing_inv _ hn,mul_one] at he
    exact he.symm
  have hij := congrArg (fun x => x i j) hb
  dsimp [a] at hij
  by_contra h'
  simp [mul_diagonal,diagonal_mul, h',hne.symm] at hij
end Along

structure Graded (v : D → I) (A : Setup D) : Prop where
  lower : Along v (matC A.L)
  upper : Along v (matC A.U)
  raw : Along v (matC A.K)

namespace Graded
variable {A : Setup D} (h : Graded v A)
include h

theorem T : Along v A.gate.T := by rw [A.gate_T]; exact h.lower.mul h.upper
theorem C : Along v A.gate.C := by rw [A.gate_C]; exact (h.upper.trans.mul h.raw).mul h.upper
theorem F : Along v A.gate.F := (h.T.mul h.C).mul (h.T.inv A.gate.det)
theorem back : Along v (matC A.U)⁻¹ := h.upper.inv A.detU

#print axioms F
end Graded
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
