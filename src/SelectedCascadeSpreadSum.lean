import SelectedCascadeBoard
/-! Reindexing direct sums of the real matrix gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Matrix Jacobi Jacobi.Trail
namespace Gauge

variable {D I : Type} {Y : I → Type}
  [Fintype D] [Fintype I] [∀ i, Fintype (Y i)]
  (e : (Σ i, Y i) ≃ D) {b : D → Band}


def spread (M : ∀ i, Matrix (Y i) (Y i) ℝ) : Matrix D D ℝ :=
  (blockDiagonal' M).submatrix e.symm e.symm

variable (M N : ∀ i, Matrix (Y i) (Y i) ℝ)

omit [Fintype D] [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_here (i : I) (x y : Y i) :
    spread e M (e ⟨i,x⟩) (e ⟨i,y⟩) = M i x y := by
  simp only [spread,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal'_apply_eq]

omit [Fintype D] [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_there {i j : I} (h : i ≠ j) (x : Y i) (y : Y j) :
    spread e M (e ⟨i,x⟩) (e ⟨j,y⟩) = 0 := by
  simp only [spread,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal'_apply_ne _ _ _ h]

omit [Fintype D] [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_transpose :
    (spread e M)ᵀ = spread e (fun i => (M i)ᵀ) := by
  unfold spread
  rw [←blockDiagonal'_transpose]; rfl

theorem spread_mul : spread e M * spread e N = spread e (fun i => M i * N i) := by
  unfold spread
  rw [submatrix_mul_equiv,blockDiagonal'_mul]

omit [Fintype D] [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_sub : spread e M - spread e N = spread e (fun i => M i - N i) := by

  change _ = (blockDiagonal' (M-N)).submatrix _ _
  rw [blockDiagonal'_sub]; rfl

omit [Fintype D] [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_one : spread e (fun _ => 1) = 1 := by
  change (blockDiagonal' (1 : ∀ i, Matrix (Y i) (Y i) ℝ)).submatrix e.symm e.symm = _
  rw [blockDiagonal'_one,submatrix_one_equiv]

omit [Fintype D] [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_relation {R : D → D → Prop}
    (h : ∀ i x y, M i x y ≠ 0 → R (e ⟨i,x⟩) (e ⟨i,y⟩)) :
    ∀ x y, spread e M x y ≠ 0 → R x y := by
  intro x y
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective y
  by_cases hc : i = j
  · subst j
    rw [spread_here]
    exact h i x y
  rw [spread_there e M hc]
  exact fun hh => (hh rfl).elim

#print axioms spread_relation
end Gauge
end ErdosWoods.Comparison.Orders.Cascade
