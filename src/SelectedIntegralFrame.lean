import SelectedFlagMetric

/-!
# The integral tap frame and its archimedean realization

Restrict the same integral basis along the coefficient-field inclusion
and then map into any of the absolute realizations. At every finite
place, unimodularity makes the first-row supremum exactly one.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

open ErdosWoods.Comparison.Four.Spectral
open OAI.NumberTheory.Beal.Jets hiding Slot

namespace FlagBasis
variable {R S : Type*} [CommRing R] [CommRing S] (B : FlagBasis R)

theorem inverse_mul : B.inverse * B.direct = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [direct,inverse,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination B.det

theorem map_direct (f : R →+* S) :
    (B.map f).direct = f.mapMatrix B.direct := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem map_inverse (f : R →+* S) :
    (B.map f).inverse = f.mapMatrix B.inverse := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map,inverse]

open Selected
variable {E : Type*} [Field E] [NumberField E]

theorem first_norm (F : FlagBasis (𝓞 E)) (v : FinPlace E) :
    v.place.abvMax (((F.map (algebraMap (𝓞 E) E)).direct) 0) = 1 := by
  rw [sup_two]
  change max (v.abv (F.a:E)) (v.abv (F.b:E)) = 1
  apply le_antisymm (max_le (v.abv_le_one _) (v.abv_le_one _))
  have hd : (F.a:E) * F.d - F.b * F.c = 1 := by
    change (algebraMap (𝓞 E) E) F.a * (algebraMap (𝓞 E) E) F.d -
      (algebraMap (𝓞 E) E) F.b * (algebraMap (𝓞 E) E) F.c = 1
    rw [← map_mul,← map_mul,← map_sub,F.det,map_one]
  have hn := v.isNonarchimedean ((F.a:E) * F.d) (-(F.b:E) * F.c)
  rw [neg_mul,← sub_eq_add_neg,hd,map_one,AbsoluteValue.map_neg,map_mul,map_mul] at hn
  exact hn.trans (max_le_max (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _))
    (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)))

theorem finite_free (F : FlagBasis (𝓞 E)) (n : ℕ) (i : Rows n) (v : FinPlace E) :
    finitePivot (F.map (algebraMap (𝓞 E) E)).direct n i v = 0 := by
  simp [finitePivot,det_direct,finiteLog,first_norm]

end FlagBasis

namespace Radicals
open Selected Descent
variable {E : Type} [Field E] [NumberField E] {q : Ratio}
  (r : Radicals q.value E) (v : FinPlace E)

def integralFrame : FlagBasis (𝓞 E) :=
  (r.frameAt v).map (RingOfIntegers.mapRingHom r.coeff.val.toRingHom)

theorem integralFrame_arch :
    (r.integralFrame v).map (algebraMap (𝓞 E) E) = r.archFrame v := rfl

theorem archFrame_finite (w : FinPlace E) (n : ℕ) (i : Rows n) :
    finitePivot (r.archFrame v).direct n i w = 0 :=
  (r.integralFrame v).finite_free n i w

theorem archFrame_price (n : ℕ) (i : Rows n) :
    archPivot r.z (r.archFrame v).direct n i =
      (2 * (i.val:ℝ) - n) * (log 2 / 2) - log (n.choose i.val) / 2 := by
  have h := r.rowPrice_eq (M:=(r.archFrame v).direct)
    (by rw [FlagBasis.det_direct];exact one_ne_zero) n i
  simpa only [rowPrice,r.archFrame_finite,mul_zero,finsum_zero,add_zero,r.archFrame_height] using h

variable {P : Prism v.resPrime r.coeff} {Q : Prism v.resPrime E}

theorem frame_inverse_map (m : Restriction r.coeff.val.toRingHom P Q) :
    m.map.mapMatrix (P.of.mapMatrix (r.frameAt v).inverse) =
    Q.of.mapMatrix (r.integralFrame v).inverse := by
  rw [integralFrame,FlagBasis.map_inverse]
  exact Matrix.ext (fun i j => m.of _)

theorem frame_left (Q : Prism v.resPrime E) :
    (r.integralFrame v).direct.map Q.of * Q.of.mapMatrix (r.integralFrame v).inverse = 1 :=
  (map_mul Q.of.mapMatrix _ _).symm.trans <| by rw [FlagBasis.mul_inverse,map_one]

theorem frame_right (Q : Prism v.resPrime E) :
    Q.of.mapMatrix (r.integralFrame v).inverse * (r.integralFrame v).direct.map Q.of = 1 :=
  (map_mul Q.of.mapMatrix _ _).symm.trans <| by rw [FlagBasis.inverse_mul,map_one]

end Radicals
end ErdosWoods.Comparison.Orders
