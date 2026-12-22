import SpectralCompatible
import SelectedMoments

/-!
# The exact field-valued flags in the slot presentation
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open Matrix

def face (u : Class E s) : Pairing (𝓞 E) :=
  Relative.constants ((forget u.2).elim 1 r.packetRows) u.1

def image (u : Class E s) : Pairing E := (algebraMap (𝓞 E) E).mapMatrix (r.face u)

def metricPair (u : Class E s) : Pairing E := r.image u * (Q r.z)⁻¹

theorem image_det (u : Class E s) : (r.image u).det ≠ 0 := by
  let a := (forget u.2).elim 1 r.packetRows
  have ha : a.det ≠ 0 := by
    unfold a
    cases forget u.2 with
    | none => simp
    | some i => exact r.packet_det _
  rw [image,← RingHom.map_det,face,Relative.constants,← RingHom.map_det,scaled,Matrix.det_smul]
  change u.1.symm (((discr E:𝓞 E)^Fintype.card (Fin 2) * a.det:𝓞 E):E) ≠ 0
  exact (map_ne_zero_iff _ u.1.symm.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr
    (mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr (discr_ne_zero E))) ha))

theorem metricPair_eq (u : Class E s) : r.metricPair u * Q r.z = r.image u := by
  rw [metricPair,Matrix.mul_assoc,nonsing_inv_mul _ (by
    rw [det_Q];exact isUnit_iff_ne_zero.mpr r.signed_det),Matrix.mul_one]

theorem metricPair_det (u : Class E s) : (r.metricPair u).det ≠ 0 := by
  have he := r.image_det u
  rw [← r.metricPair_eq,det_mul] at he
  exact left_ne_zero_of_mul he

theorem metricPair_chart (u : Class E s) (σ : E →+* ℂ) :
    (r.metricPair u).map σ = chart r.z σ (r.image u) := by
  rw [metricPair,chart,metric,← Matrix.map_mul]

theorem face_eq (x : Board E F) :
    r.face (r.cls F x) = Relative.constants (r.sheetRows F (r.cellLabel F x.1 x.2)) x.1 := by
  simp [face,cls,decode,sheetRows]

def actual (s : Size) (n : ℕ) : BasisData E (Class E s) n where
  L := Q r.z
  A := r.metricPair
  regular := r.metricPair_det
  T u := Classical.choice (Symmetric.Approx.exists_tuning n (r.metricPair_det u))

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

theorem marker_eq (x : Board E F) :
    (r.actual s (2*m)).marker (V.schedule r F) x =
      (algebraMap (𝓞 E) E).mapMatrix
        (Relative.constants (r.sheetRows F (r.cellLabel F x.1 x.2)) x.1) := by
  change r.metricPair (r.cls F x) * Q r.z = _
  rw [r.metricPair_eq,image,r.face_eq]

#print axioms marker_eq
end Settings
end ErdosWoods.Comparison.Orders.Radicals
