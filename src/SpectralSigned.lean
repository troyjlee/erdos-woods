import SpectralUnitMoves
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Signed changes with at most one off-diagonal layer

A coordinate can be a source or a recipient of a nonzero
off-diagonal term. It cannot have both roles. This criterion
restricts directly to every active minor.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix
open scoped Classical
variable {E : Type} [Field E] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {q : ι → ℕ} {o : κ → ℕ} {a : ν → ℕ}

theorem diagonal_sign {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α E)
    (diag : ∀ i, M i i ^ 2 = 1) (off : ∀ i j, i ≠ j → M i j = 0) :
    M.det ^ 2 = 1 := by
  have he : M = diagonal (fun i => M i i) := by
    ext i j
    by_cases h : i = j
    · subst j; rw [diagonal_apply_eq]
    · rw [off i j h,diagonal_apply_ne _ h]
  calc
    M.det ^ 2 = (diagonal fun i => M i i).det ^ 2 := congrArg (fun A => A.det ^ 2) he
    _ = 1 := by rw [det_diagonal,← prod_pow]; exact prod_eq_one fun i _ => diag i

theorem two_sign {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α E) (p : α → Prop)
    (diag : ∀ i, M i i ^ 2 = 1)
    (off : ∀ i j, i ≠ j → M i j ≠ 0 → p i ∧ ¬p j) : M.det ^ 2 = 1 := by
  have h (i) (hi : ¬p i) (j) (hj : p j) : M i j = 0 := by
    by_contra e
    exact hi (off i j (fun h => hi (h ▸ hj)) e).1
  rw [M.twoBlockTriangular_det p h, mul_pow]
  have h₁ : (M.toSquareBlockProp p).det ^ 2 = 1 := by
    apply diagonal_sign _ (fun i => diag i.val)
    intro i j hij
    by_contra e
    exact (off i.val j.val (fun h => hij (Subtype.ext h)) e).2 j.property
  have h₂ : (M.toSquareBlockProp (fun i => ¬p i)).det ^ 2 = 1 := by
    apply diagonal_sign _ (fun i => diag i.val)
    intro i j hij
    by_contra e
    exact i.property (off i.val j.val (fun h => hij (Subtype.ext h)) e).1
  rw [h₁,h₂,mul_one]

omit [Fintype κ] in
theorem Adapted.signed (T : Adapted E q o) (p : ι → Prop)
    (diag : ∀ i, T.M (T.e i) i ^ 2 = 1)
    (off : ∀ i j, i ≠ j → T.M (T.e i) j ≠ 0 → p i ∧ ¬p j) : T.UnitVolume := by
  intro m
  apply two_sign (T.minor m) (fun i => p i.val) (fun i => diag i.val)
  exact fun i j h => off i.val j.val (fun e => h (Subtype.ext e))

#print axioms Adapted.signed
end ErdosWoods.Comparison.Orders.Filtration
