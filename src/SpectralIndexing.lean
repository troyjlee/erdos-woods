import SpectralComplete
import Mathlib.Data.Prod.Lex

/-!
# Ordering one symmetric block and all scalar outputs

Break ties arbitrarily within a grade. The active block has grade
zero and comprises all the symmetric rows, including those with
zero order in a given slot.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Matrix Finset Sum
open ErdosWoods.Comparison.Orders.Symmetric (Rows rho Pairing)
open scoped Classical
variable {E X J : Type} [Field E] {n : ℕ}

def Index (_g : J → ℤ) := Option J

namespace Index
variable (g : J → ℤ)

def main : Index g := none
def scalar (i : J) : Index g := some i

def forget : Index g ≃ Option J := Equiv.refl _

variable [Fintype J]
instance : Fintype (Index g) := Fintype.ofEquiv _ (forget g).symm

def grade (i : Index g) := Option.elim (forget g i) 0 g

def key (i : Index g) : ℤ ×ₗ Fin (Fintype.card (Index g)) :=
  toLex (grade g i,Fintype.equivFin _ i)

instance : LinearOrder (Index g) := LinearOrder.lift' (key g)
  (fun _ _ h => (Fintype.equivFin _).injective (congrArg (fun p => (ofLex p).2) h))

theorem below {i j : Index g} (h : grade g i < grade g j) : i < j :=
  show key g i < key g j from Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

def degree (n : ℕ) (i : Index g) := Option.elim (forget g i) n (fun _ => 0)

def co (n : ℕ) : Column (degree g n) ≃ Rows n ⊕ J where
  toFun a := match (a : (i : Option J) × Rows (Option.elim i n (fun _ => 0))) with
    | ⟨none,k⟩ => inl k
    | ⟨some j,_⟩ => inr j
  invFun := Sum.elim (fun i => ⟨main g,i⟩) (fun j => ⟨scalar g j,0⟩)
  left_inv := by
    rintro ⟨i,k⟩
    change Option J at i
    cases i
    · rfl
    · have hk : k = 0 := Subsingleton.elim (α:=Fin 1) _ _
      subst k
      rfl
  right_inv := by rintro (i|j) <;> rfl

omit [Fintype J] in
@[simp] theorem co_main (i : Rows n) : co g n ⟨main g,i⟩ = inl i := rfl
omit [Fintype J] in
@[simp] theorem co_scalar (j : J) (i : Rows (degree g n (scalar g j))) :
    co g n ⟨scalar g j,i⟩ = inr j := rfl

omit [Fintype J] in
theorem grade_eq (a : Column (degree g n)) :
    position g (co g n a) = grade g a.1 := by
  obtain ⟨i,k⟩ := a
  change Option J at i
  cases i <;> rfl

theorem lift_prior (a b : Column (degree g n)) :
    prior g (co g n a) (co g n b) → earlier a b := by
  unfold prior
  rw [grade_eq,grade_eq]
  exact below _

#print axioms lift_prior
end Index
end ErdosWoods.Comparison.Orders.Filtration
