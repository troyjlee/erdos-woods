import SpectralIndexing

/-!
# The scalar outputs are exactly the degree-zero blocks
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Matrix Finset Sum
open ErdosWoods.Comparison.Orders.Symmetric (Rows rho Pairing)
open scoped Classical
variable {E X J : Type} [Field E] {n : ℕ}

namespace Index
variable (g : J → ℤ) (u : X → Rows n → ℕ) (r : X → J → ℕ)
  (P : X → Pairing E)

def orders (x : X) (a : Column (degree g n)) := Sum.elim (u x) (r x) (co g n a)

def pair (x : X) (i : Index g) : Pairing E :=
  Option.elim (forget g i) (P x) (fun _ => 1)

@[simp] theorem orders_main (x : X) (i : Rows n) :
    orders g u r x ⟨main g,i⟩ = u x i := rfl

@[simp] theorem orders_scalar (x : X) (j : J) (i : Rows (degree g n (scalar g j))) :
    orders g u r x ⟨scalar g j,i⟩ = r x j := rfl

@[simp] theorem pair_main (x : X) : pair g P x (main g) = P x := rfl
@[simp] theorem pair_scalar (x : X) (j : J) : pair g P x (scalar g j) = 1 := rfl

theorem main_ne_scalar (j : J) : main g ≠ scalar g j := by
  change (none : Option J) ≠ some j
  simp

theorem scalar_eq (i j : J) : scalar g i = scalar g j ↔ i = j := Option.some_inj

variable [Fintype J]

def whole : Scene E X (Rows n) := ⟨u,fun x => rho n (P x)⟩

theorem same_blocks :
    ((whole u P).pair (packets E r)).Names
      (blocks (orders g u r) (pair g P)) (co g n) where
  order _ _ := rfl
  rows x := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change Option J at i j
    cases i <;> cases j
    · simp only [blocks,of_apply]
      split
      · rfl
      · contradiction
    · exact dite_eq_right (main_ne_scalar g _)
    · exact dite_eq_right (main_ne_scalar g _).symm
    · rename_i i j
      by_cases he : i = j
      · subst j
        have hk : k = 0 := Subsingleton.elim (α:=Fin 1) _ _
        have hl : l = 0 := Subsingleton.elim (α:=Fin 1) _ _
        subst k l
        simp only [blocks,of_apply]
        split
        swap; · contradiction
        change rho 0 (1 : Pairing E) 0 0 = (1 : Matrix J J E) i i
        rw [Symmetric.rho_one,one_apply_eq,one_apply_eq]
      · exact (dite_eq_right (mt (scalar_eq g i j).mp he)).trans (one_apply_ne he).symm

#print axioms same_blocks
end Index
end ErdosWoods.Comparison.Orders.Filtration
