import SpectralAxisPrice

/-!
# Direct sums of matrices on the fibres of a partition
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Finset Matrix Real OAI.NumberTheory.Beal
open scoped Classical Matrix ComplexConjugate
namespace Sections
variable {D G : Type} [Fintype D] [Fintype G] (q : D → G)

abbrev Part (q : D → G) (c : G) := {i // q i = c}

def join (M : ∀ c, Matrix (Part q c) (Part q c) ℝ) : Matrix D D ℝ :=
  let e := (Equiv.sigmaFiberEquiv q).symm
  (blockDiagonal' M).submatrix e e

variable (M N : ∀ c, Matrix (Part q c) (Part q c) ℝ)

omit [Fintype D] [Fintype G] in
theorem entry {c : G} (i j : Part q c) :
    join q M i.val j.val = M c i j := by
  let e := Equiv.sigmaFiberEquiv q
  change blockDiagonal' M (e.symm (e ⟨c,i⟩)) (e.symm (e ⟨c,j⟩)) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]
  simp [blockDiagonal'_apply]

omit [Fintype D] [Fintype G] in
theorem off {i j : D} (h : q i ≠ q j) : join q M i j = 0 := by
  exact blockDiagonal'_apply_ne M (k:=q i) (k':=q j) ⟨i,rfl⟩ ⟨j,rfl⟩ h

theorem sum_all (f : D → ℝ) :
    ∑ i, f i = ∑ c : G, ∑ i : Part q c, f i.val := by
  rw [←Fintype.sum_sigma (fun p : (c : G) × Part q c => f p.2.val)]
  exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv q).symm _ _ fun i => rfl

theorem sum_row {i : D} (f : D → ℝ) (h : ∀ j, q i ≠ q j → f j = 0) :
    ∑ j, f j = ∑ j : Part q (q i), f j.val := by
  rw [sum_all q]
  refine sum_eq_single_of_mem _ (mem_univ _) fun c _ hc => sum_eq_zero fun j _ => ?_
  exact h _ (fun he => hc (j.property.symm.trans he.symm))

omit [Fintype D] [Fintype G] in
theorem transpose_join : (join q M)ᵀ = join q (fun c => (M c)ᵀ) := by
  rw [join,transpose_submatrix,blockDiagonal'_transpose]
  rfl

theorem product : join q M * join q N = join q (fun c => M c * N c) := by
  rw [join,join,submatrix_mul_equiv,←blockDiagonal'_mul]
  rfl

omit [Fintype D] [Fintype G] in
theorem difference : join q M - join q N = join q (fun c => M c - N c) := by
  unfold join
  rw [show (fun c => M c - N c) = M - N from rfl,blockDiagonal'_sub]
  rfl

omit [Fintype D] [Fintype G] in
theorem identity : join q (fun _ => 1) = 1 := by
  ext i j
  by_cases he : q i = q j
  · have h := entry q (fun _ => 1) (c:=q i) ⟨i,rfl⟩ ⟨j,he.symm⟩
    simpa [Matrix.one_apply,Subtype.ext_iff] using h
  rw [off q _ he,Matrix.one_apply,ite_eq_right (fun h => he (congrArg q h))]

#print axioms product
end Sections
end ErdosWoods.Comparison.Orders.Cascade
