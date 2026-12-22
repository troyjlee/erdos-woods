import SpectralBuild

/-!
# Simultaneous frames and the final order filtration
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

structure BasisData (E I : Type) [Field E] (n : ℕ) where
  L : Pairing E
  A : I → Pairing E
  regular : ∀ r, (A r).det ≠ 0
  T : ∀ r, Tuning n (A r)

namespace BasisData

variable (B : BasisData E I (2*m))

omit [CharZero E] in
theorem choose [NumberField E] (L : Pairing E) (A : I → Pairing E)
    (h : ∀ r, (A r).det ≠ 0) :
    ∃ B : BasisData E I n, B.L = L ∧ B.A = A := by
  let T := fun r => Classical.choice (Symmetric.Approx.exists_tuning n (h r))
  exact ⟨⟨L,A,h,T⟩,rfl,rfl⟩

def frames : Frames E I m where
  M r := (B.T r).matrix
  R r := (B.T r).inverse
  left r := (B.T r).left (B.regular r)
  right r := (B.T r).right (B.regular r)

theorem bound : B.frames.Bound (arch E) (rowBound (2*m)) :=
  fun r w hw => (B.T r).bounds w hw

theorem det : ∀ r, (B.frames.M r).det = 1 :=
  fun r => (B.T r).det (B.regular r)

variable (S : Schedule X G I m)

def marker (x : X) := B.A (S.tag x) * B.L

def output : Scene E X (Rows (2*m)) where
  order := S.list m m
  rows x := rho _ (B.marker S x)

omit [CharZero E] in
theorem mono (x : X) : Monotone (S.list m m x) := by
  intro i j hij
  rw [S.last,S.last]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _) _

def final (x : X) : Adapted E ((S.stage B.frames m m).order x) ((B.output S).order x) where
  e := Equiv.refl _
  order _ := rfl
  M := (B.T (S.tag x)).restore
  higher _ _ h := (B.T (S.tag x)).upper (lt_of_not_ge fun h' =>
    (not_le.mpr h) (mono S x h'))

theorem volume (x : X) (k : ℕ) :
    (B.final S x).volume k =
      ∏ i : Active (S.list m m x) k, (B.T (S.tag x)).restore i.val i.val := by
  have he : ((B.final S x).minor k).IsUpperTriangular :=
    fun i j hj => (B.T (S.tag x)).upper (show j.val < i.val from hj)
  let _ : DecidableEq (Rows (2*m)) := fun _ _ => Classical.propDecidable _
  exact det_of_isUpperTriangular he

theorem regular_final (x : X) : (B.final S x).Regular := by
  intro k
  rw [volume]
  exact prod_ne_zero_iff.mpr fun i _ => (B.T _).diagonal_ne (B.regular _) _

def finish : Move (S.stage B.frames m m) (B.output S) (fun _ _ => False) where
  L := Tuning.coordinates (2*m) B.L
  T := B.final S
  regular := B.regular_final S
  leading x i j _ :=
    congrArg (fun M : Block E (2*m) => M i j) ((B.T (S.tag x)).restriction (B.regular (S.tag x)) B.L)

#print axioms regular_final
end BasisData
end ErdosWoods.Comparison.Orders.Filtration.Clip
