import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Taylor

/-! # Translation of the one-variable elimination determinant -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Three.Bridge.Resultant
open Polynomial

variable {A : Type} [CommRing A] [IsDomain A]

private theorem translate_field {L : Type} [Field L] [IsAlgClosed L]
    (f g : L[X]) (a : L) {n : ℕ} (hf : f.natDegree = n) (hg : g.natDegree ≤ n) :
    resultant (taylor a f) (taylor a g) n n = resultant f g n n := by
  have roots : (taylor a f).roots.map (fun x => x+a) = f.roots := by
    simpa only [map_one,one_mul,taylor_apply] using map_roots_comp_C_mul_X_add_C f 1 a isUnit_one
  have u := resultant_eq_prod_eval (taylor a f) (taylor a g) n
    (by rwa [natDegree_taylor]) (IsAlgClosed.splits _)
  rw [natDegree_taylor,hf,leadingCoeff_taylor] at u
  have v := resultant_eq_prod_eval f g n hg (IsAlgClosed.splits _)
  rw [hf] at v
  rw [u,v,←roots, Multiset.map_map]
  simp only [Function.comp_def, taylor_eval]

abbrev FieldOf (A : Type) [CommRing A] [IsDomain A] := AlgebraicClosure (FractionRing A)

def into (A : Type) [CommRing A] [IsDomain A] : A →+* FieldOf A :=
  (algebraMap (FractionRing A) _).comp (algebraMap A _)

theorem into_inj : Function.Injective (into A) :=
  (algebraMap (FractionRing A) (FieldOf A)).injective.comp (IsFractionRing.injective A _)

theorem translate (f g : A[X]) (a : A) {n : ℕ} (hf : f.natDegree = n) (hg : g.natDegree ≤ n) :
    resultant (taylor a f) (taylor a g) n n = resultant f g n n := by
  apply into_inj
  rw [←resultant_map_map,←resultant_map_map,map_taylor,map_taylor]
  exact translate_field _ _ _ ((natDegree_map_eq_of_injective into_inj _).trans hf)
    (natDegree_map_le.trans hg)

end ErdosWoods.Three.Bridge.Resultant
