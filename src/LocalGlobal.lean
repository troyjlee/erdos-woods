import RelativeMatrices

/-!
# Global cleared packets and their heights

All automorphisms use the same integral multiplier, including the
discriminant needed to lift both jets. Compute the projective height
of each global packet in the metric attached to z and the sum over
both columns after including the actual Galois multiplicities.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset
open ErdosWoods.Comparison.Orders.Symmetric
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

namespace IntegralPair
variable {E : Type} [Field E] [NumberField E] {x : Fin 2 → E} (C : IntegralPair x)

def multiplier : ℤ := discr E * C.scale

theorem multiplier_ne : C.multiplier ≠ 0 := mul_ne_zero (discr_ne_zero E) C.scale_ne

theorem multiplier_cast : (C.multiplier:E) ≠ 0 := Int.cast_ne_zero.mpr C.multiplier_ne

theorem scaled_value (i j : Fin 2) :
    (Relative.scaled C.rows i j:E) = (C.multiplier:E) * C.basis.direct i j := by
  change (algebraMap (𝓞 E) E) ((discr E:𝓞 E) * C.rows i j) = _
  rw [map_mul,map_intCast]
  change (discr E:E) * (C.rows i j:E) = _
  rw [C.value,multiplier,Int.cast_mul,mul_assoc]

theorem scaled_first (j : Fin 2) :
    (Relative.scaled C.rows 0 j:E) = (C.multiplier:E) * x j := by
  rw [C.scaled_value,C.first]

theorem scaled_det : (Relative.scaled C.rows).det = (C.multiplier:𝓞 E)^2 := by
  rw [Relative.scaled,det_smul,C.det,multiplier,Int.cast_mul,mul_pow,Fintype.card_fin]

theorem constants_det (g : Gal(E/ℚ)) :
    (Relative.constants C.rows g).det = (C.multiplier:𝓞 E)^2 := by
  rw [Relative.constants,← RingHom.map_det,C.scaled_det,map_pow,map_intCast]

theorem constants_first (g : Gal(E/ℚ)) (j : Fin 2) :
    (Relative.constants C.rows g 0 j:E) = (C.multiplier:E) * g.symm (x j) := by
  change g.symm (Relative.scaled C.rows 0 j:E) = _
  rw [C.scaled_first,map_mul,map_intCast]

theorem constants_height (g : Gal(E/ℚ)) {z : E} (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) :
    Selected.height z (fun j => (Relative.constants C.rows g 0 j:E)) =
      Selected.height z (fun j => g.symm (x j)) := by
  simp only [C.constants_first g]
  apply Selected.height_scale hz _ C.multiplier_cast
  intro he
  apply hx
  ext i
  exact g.symm.injective ((congrFun he i).trans (map_zero _).symm)

end IntegralPair

namespace Radicals
open Selected
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)

/-- Use the standard integral pair on unused slots. -/
def packetRows (x : Slot) : Pairing (𝓞 E) :=
  if h : r.mark x ≠ 0 then (IntegralPair.make h).rows else 1

theorem packet_det (x : Slot) : (r.packetRows x).det ≠ 0 := by
  unfold packetRows
  split
  · rw [IntegralPair.det]
    exact pow_ne_zero _ (Int.cast_ne_zero.mpr (IntegralPair.scale_ne _))
  rw [det_one]
  exact one_ne_zero

def globalRow (x : Slot) (g : Gal(E/ℚ)) : Fin 2 → E :=
  fun i => (Relative.constants (r.packetRows x) g 0 i:E)

theorem global_height {s : Size} (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b)
    (g : Gal(E/ℚ)) {x : Slot} (hx : x ∈ s.slots) :
    height r.z (r.globalRow x g) = height r.z (fun i => g.symm (r.mark x i)) := by
  have hn := r.mark_ne hq small hx
  unfold globalRow packetRows
  rw [dite_eq_left hn]
  exact (IntegralPair.make hn).constants_height g r.signed_det hn

theorem global_total [IsGalois ℚ E] {s : Size} (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) :
    (∑ g : Gal(E/ℚ), ∑ x ∈ slots s (r.col g),
      (x.mass s:ℝ) * height r.z (r.globalRow x g)) =
        (r.lifts.degree:ℝ) * ∑ b, r.markHeight s b := by
  rw [← r.lifted_marks_total s]
  refine sum_congr rfl fun g _ => sum_congr rfl fun x hx => ?_
  exact congrArg ((x.mass s:ℝ) * ·) (r.global_height hq small g (mem_slots.mp hx).1)

#print axioms global_total
end Radicals
end ErdosWoods.Comparison.Orders
