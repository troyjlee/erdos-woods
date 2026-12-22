import SelectedMoments
import LocalGlobal

/-!
# Height moments of the actual cleared packet

Every slot of the two columns has a global matrix of cleared conjugates.
Centering over its symmetric rows removes the binomial contribution,
independently of the offsets of the different slots.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

open ErdosWoods.Comparison.Four.Spectral

namespace Selected
variable {E : Type*} [Field E] [NumberField E]

def centered (z : E) (M : Pairing E) (n : ℕ) (a b : ℝ) :=
  (∑ i : Rows n, ((i.val:ℝ)*a+b) * rowPrice z M n i) -
  (n*a/2 + b) * ∑ i : Rows n, rowPrice z M n i

end Selected

namespace Radicals
open Selected
variable {E : Type} [Field E] [NumberField E] {q : Ratio} (r : Radicals q.value E)

def globalMatrix (x : Slot) (g : Gal(E/ℚ)) : Pairing E :=
  (algebraMap (𝓞 E) E).mapMatrix (Relative.constants (r.packetRows x) g)

theorem globalMatrix_det (x : Slot) (g : Gal(E/ℚ)) :
    (r.globalMatrix x g).det ≠ 0 := by
  rw [globalMatrix,← RingHom.map_det,Relative.constants,← RingHom.map_det]
  change g.symm ((Relative.scaled (r.packetRows x)).det:E) ≠ 0
  have hp : ((r.packetRows x).det:E) ≠ 0 := fun h => r.packet_det x (Subtype.ext h)
  rw [Relative.scaled,det_smul]
  change g.symm ((algebraMap (𝓞 E) E) _) ≠ 0
  rw [map_mul,map_pow,map_intCast]
  exact (map_ne_zero_iff _ g.symm.injective).mpr
    (mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr (discr_ne_zero E))) hp)

theorem globalMatrix_first (x : Slot) (g : Gal(E/ℚ)) :
    r.globalMatrix x g 0 = r.globalRow x g := rfl

theorem globalMatrix_centered (x : Slot) (g : Gal(E/ℚ)) (n : ℕ) (a b : ℝ) :
    centered r.z (r.globalMatrix x g) n a b =
      J n * a * height r.z (r.globalRow x g) :=
  r.rowPrice_centered (r.globalMatrix_det x g) n a b

variable [IsGalois ℚ E]

theorem global_centered_total {s : Size} (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b)
    (n : ℕ) (offset : Gal(E/ℚ) → Slot → ℝ) :
    (∑ g : Gal(E/ℚ), ∑ x ∈ slots s (r.col g),
      centered r.z (r.globalMatrix x g) n (x.mass s) (offset g x)) =
        J n * ((r.lifts.degree:ℝ) * ∑ b, r.markHeight s b) := by
  rw [← r.global_total hq small,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [r.globalMatrix_centered,mul_assoc]

end Radicals
end ErdosWoods.Comparison.Orders
