import SelectedCascadeAlong
/-! Cutting a wiring along its output ages preserves the contraction. -/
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
variable {R : Matrix D D ℂ} {r : ℝ}

def cut (R : Matrix D D ℂ) (f : D → Prop) : Matrix D D ℂ :=
  of (fun i j => if f i then R i j else 0)

omit [Fintype D] in
theorem cut_ne {f} {i j} (h : cut R f i j ≠ 0) : f i ∧ R i j ≠ 0 := by
  by_cases hp : f i <;> simp_all [cut]

theorem cut_damp (h : Damping R r) (f) : Damping (cut R f) r := by
  have cap (x : D → ℂ) : size (fun i => if f i then x i else 0) ≤ size x := by
    rw [size_eq,size_eq]
    apply sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    simp
  refine ⟨h.pos,h.bound,fun x => ?_,fun x => ?_⟩
  · have he : cut R f *ᵥ x = (fun i => if f i then (R *ᵥ x) i else 0) := by
      funext i
      simp only [mulVec,dotProduct,cut,of_apply]
      by_cases hp : f i <;> simp [hp]
    rw [he]
    exact (cap _).trans (h.fwd x)
  · have he : (cut R f)ᵀ *ᵥ x = Rᵀ *ᵥ (fun i => if f i then x i else 0) := by
      funext i
      simp only [mulVec,dotProduct,cut,transpose_apply,of_apply]
      apply sum_congr rfl
      intro j _
      by_cases hp : f j <;> simp [hp]
    rw [he]
    exact (h.rev _).trans (mul_le_mul_of_nonneg_left (cap _) (sq_nonneg _))

end Gate

structure Aged (a : D → ℝ) (A : Setup D) (R : Matrix D D ℂ)  : Prop extends Graded a A where
  jump : ∀ i j, R i j ≠ 0 → a i = a j + 1
  gap : ∀ i j, a i < a j → a i + 1 ≤ a j

namespace Aged
variable (a : D → ℝ) (R : Matrix D D ℂ)
open Gate

def early (t : ℝ) := cut R (fun i => a i < t)
def cell (t : ℝ) := cut R (fun i => a i = t)
def upto (t : ℝ) := cut R (fun i => a i ≤ t)

omit [Fintype D] in
theorem split_at (t) : upto a R t = early a R t + cell a R t := by
  ext i j
  rcases lt_trichotomy (a i) t with h|h|h
  · simp [upto,cell,early,cut,h,h.le,h.ne]
  · simp [upto,cell,early,cut,h]
  simp [upto,cell,early,cut,h.not_ge,h.not_gt,h.ne']

end Aged
#print axioms Gate.cut_damp
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
