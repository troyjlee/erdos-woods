import SpectralCoupledRows
import SpectralMiddle

/-!
# All literal coordinates are visible at the common midpoint depth
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset Matrix
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X}
  {t h : ℝ} {D : Type} [CommRing D] {U : Reading L E}
variable {V F G : Reading L E}
variable {R : Type} [Fintype R] {M T : Matrix R R D}
  {x y : R → X → D}

def listen (L : Series u) (E : Env X) (t : ℝ) (x : R → X → D) :=
  univ.sup fun i => see L E t (x i)

theorem listens :
    listen L E t x ≤ U ↔ ∀ i, x i ∈ visible D U t := by
  simp [listen,Finset.sup_le_iff,mem_visible]

omit [CommRing D] in
theorem Middle.collect (h : ∀ i, Middle F G (see L E t (x i))) :
    Middle F G (listen L E t x) :=
  Middle.list _ _ fun i _ => h i

theorem Middle.line (h : Middle F G (listen L E t x)) (i : R) :
    Middle F G (see L E t (x i)) :=
  h.mono (mem_visible.mp (listens.mp le_rfl i))

variable [IsDomain D] [DecidableEq R]

theorem invertible_visible (hm : M.det ≠ 0)
    (hx : ∀ i, applyRows M x i ∈ visible D U t) :
    ∀ i, x i ∈ visible D U t := by
  intro i
  apply visible_divide hm
  have hh := rows_all hx M.adjugate i
  rw [←rows_mul,adjugate_mul,rows_smul,Pi.smul_apply] at hh
  simpa [applyRows,Matrix.one_apply,ite_smul] using hh

theorem Middle.coordinates (hm : M.det ≠ 0) (ht : T.det ≠ 0)
    (hy : Middle F G (listen L E t y))
    (hc : Middle F G (listen L E t (coupled T (applyRows M x) y))) :
    Middle F G (listen L E t x ⊔ listen L E t y) := by
  apply (hy.both hc).mono
  refine sup_le (listens.mpr (invertible_visible hm (invertible_visible ht ?_))) le_sup_left
  intro i
  exact recover_coupled (listens.mp le_sup_right i) (listens.mp le_sup_left i)

#print axioms Middle.coordinates

end ErdosWoods.Comparison.Orders.Tree.Polar
