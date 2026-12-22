import SpectralBlocks

/-!
# Producing all the field lifts of the symmetric schedule

There is a single matrix on the packet rows, independent of the
slot. Its active minors are computed up to sign, so there is no
accumulated determinant error from the lifting operations.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}
variable {Y : Type} {K Z : ℕ} {S : Schedule X G I m}
  {P : Extension X Y (Rows (2*m)) K d Z} {c : X → X → ℝ}
variable {E : Type} [Field E] {W : Set (AbsoluteValue E ℝ)} {a : ℝ}
open ErdosWoods.Comparison.Orders.Symmetric (Tuning Pairing Block rho pivotSq arch rowBound)
variable [CharZero E]

namespace BasisData
variable (B : BasisData E I (2*m)) (S : Schedule X G I m)
  (F : Recipe (blank E X) (S.stage B.frames m m))

def mapToBlocks :
    Move (packets E F.input)
      (blocks (Index.orders F.process.grade (S.list m m) F.output)
        (Index.pair F.process.grade (B.marker S))) earlier :=
  (Process.complete (B.finish S) F.process).rename (Scene.names_self _)
    (Index.same_blocks _ _ _ _) (Index.lift_prior _)

def fields (x : X) :
    Lift (B.mapToBlocks S F).L (F.input x)
      (Index.orders F.process.grade (S.list m m) F.output x)
      (Index.pair F.process.grade (B.marker S) x) 1 :=
  (B.mapToBlocks S F).lift x

theorem matrix :
    (B.mapToBlocks S F).L =
      (F.process.supply.L * fromBlocks (Tuning.coordinates (2*m) B.L) 0 0 1).submatrix
        (Equiv.refl F.In) (Index.co F.process.grade (2*m)) := rfl

theorem determinant (x : X) (k : ℕ) (hk : 0 < k) :
    (((B.fields S F x).layer k hk).C.det) ^ 2 =
      (∏ i : Active (S.list m m x) k, (B.T (S.tag x)).restore i.val i.val)^2 := by
  rw [fields,Move.lift_volume,mapToBlocks]
  erw [Move.volume_rename,Process.complete_volume]
  exact congrArg (fun z : E => z^2) (B.volume S x k)

theorem bound_L [Fintype X] {n : ℕ} {a u : ℝ} (h : Account P c (arch E) F n a u)
    (σ : E →+* ℂ) :
    Controls (NumberField.InfinitePlace.mk σ).val F.process.supply.L a :=
  F.process.supply_bound (h.absolute _ ⟨σ,rfl⟩)

#print axioms determinant
#print axioms bound_L
end BasisData
end ErdosWoods.Comparison.Orders.Filtration.Clip
