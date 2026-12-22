import SpectralMove
import Mathlib.Logic.Equiv.Sum

/-!
# Independent sums of adapted row presentations

Independent assemblies need no ordering between the two families
of blocks. They can subsequently identify one grade in each family.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Matrix
open scoped Classical
variable {E : Type} [Field E] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {X : Type}
variable {μ : Type} [Fintype μ]
  {q : ι → ℕ} {o : κ → ℕ} {f : ν → ℕ} {g : μ → ℕ}
open Sum (inl inr)

namespace Adapted

def pair (T : Adapted E q o) (U : Adapted E f g) :
    Adapted E (Sum.elim q f) (Sum.elim o g) where
  e := T.e.sumCongr U.e
  order := by rintro (i|i) <;> simp [T.order,U.order]
  M := fromBlocks T.M 0 0 U.M
  higher := by
    rintro (i|i) (k|k) h
    · exact T.higher i k h
    · rfl
    · rfl
    · exact U.higher i k h

def parts (q : ι → ℕ) (f : ν → ℕ) (j : ℕ) :
    Active q j ⊕ Active f j ≃ Active (Sum.elim q f) j :=
  (Equiv.subtypeSum (p:= fun c => j ≤ Sum.elim q f c)).symm

omit [Fintype κ] in
theorem volume_reindex {σ : Type} [Fintype σ] [DecidableEq σ]
    (T : Adapted E q o) (j : ℕ) (e : σ ≃ Active q j) :
    T.volume j = ((T.minor j).submatrix e e).det :=
  (det_submatrix_equiv_self e (T.minor j)).symm

omit [Fintype κ] [Fintype μ] in
theorem volume_pair (T : Adapted E q o) (U : Adapted E f g) (j : ℕ) :
    (T.pair U).volume j = T.volume j * U.volume j := by
  have h : ((T.pair U).minor j).submatrix (parts q f j) (parts q f j) =
      fromBlocks (T.minor j) 0 0 (U.minor j) := by
    ext (i|i) (k|k) <;> rfl
  rw [volume_reindex _ j (parts q f j),h,det_fromBlocks_zero₂₁]
  rfl

end Adapted

def Scene.pair (A : Scene E X ι) (B : Scene E X κ) : Scene E X (ι ⊕ κ) where
  order x := Sum.elim (A.order x) (B.order x)
  rows x := fromBlocks (A.rows x) 0 0 (B.rows x)

omit [Fintype ι] [Fintype κ] in
theorem packets_pair (a : X → ι → ℕ) (b : X → κ → ℕ) :
    (packets E a).pair (packets E b) = packets E (fun x => Sum.elim (a x) (b x)) := by
  simp [Scene.pair, packets,fromBlocks_one]
  funext x
  ext i j
  simp [one_apply]

def splitRel (R : κ → κ → Prop) (S : μ → μ → Prop) : κ ⊕ μ → κ ⊕ μ → Prop
  | inl i, inl j => R i j
  | inr i, inr j => S i j
  | _, _ => False

namespace Move
variable {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
  {R : κ → κ → Prop} {S : μ → μ → Prop} (F : Move A B R) (G : Move C D S)

def pair : Move (A.pair C) (B.pair D) (splitRel R S) where
  L := fromBlocks F.L 0 0 G.L
  T x := (F.T x).pair (G.T x)
  regular x j := by
    erw [Adapted.volume_pair (F.T x) (G.T x)]
    exact mul_ne_zero (F.regular x j) (G.regular x j)
  leading x := by
    change ∀ i j, ¬ splitRel R S i j →
      (fromBlocks (F.T x).M 0 0 (G.T x).M *
        fromBlocks (A.rows x) 0 0 (C.rows x) * fromBlocks F.L 0 0 G.L) i j = _
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rintro (i|i) (j|j) h
    · exact F.leading x i j h
    · rfl
    · rfl
    · exact G.leading x i j h

#print axioms pair
end Move
end ErdosWoods.Comparison.Orders.Filtration
