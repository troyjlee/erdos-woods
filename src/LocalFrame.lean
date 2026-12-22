import SelectedBranches
import OrdersPower

/-!
# A global integral frame for every flag

The rows (2,√3) and (1,√3−1) start the even and odd orbits.
Right multiplication by the determinant-one matrix
[(0,−1),(1,√3)] advances the flag root by two powers.
Thus even at the ramified primes we can use one unimodular frame,
defined over the coefficient ring before taking either embedding.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField
open ErdosWoods.Comparison.Orders.Symmetric

structure FlagBasis (R : Type*) [CommRing R] where
  a : R
  b : R
  c : R
  d : R
  det : a*d - b*c = 1

namespace FlagBasis
variable {R S : Type*} [CommRing R] [CommRing S]

def identity (R : Type*) [CommRing R] : FlagBasis R := ⟨1,0,0,1,by simp⟩
def direct (B : FlagBasis R) : Pairing R := !![B.a,B.b;B.c,B.d]
def inverse (B : FlagBasis R) : Pairing R := !![B.d,-B.b;-B.c,B.a]

theorem det_direct (B : FlagBasis R) : B.direct.det = 1 := by
  simpa [direct,Matrix.det_fin_two] using B.det

theorem det_inverse (B : FlagBasis R) : B.inverse.det = 1 := by
  simp [inverse,Matrix.det_fin_two]
  linear_combination B.det

theorem mul_inverse (B : FlagBasis R) : B.direct * B.inverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [direct,inverse,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination B.det

def map (B : FlagBasis R) (f : R →+* S) : FlagBasis S where
  a := f B.a
  b := f B.b
  c := f B.c
  d := f B.d
  det := by rw [← map_mul,← map_mul,← map_sub,B.det,map_one]

def step (B : FlagBasis R) (t : R) : FlagBasis R :=
  ⟨B.b,B.b*t-B.a,B.d,B.d*t-B.c,by linear_combination B.det⟩

def frame (t : R) (ht : t^2=3) : ℕ → FlagBasis R
  | 0 => ⟨2,t,t,2,by linear_combination -ht⟩
  | 1 => ⟨1,t-1,0,1,by simp⟩
  | n+2 => (frame t ht n).step t

variable {L : Type*} [Field L]

def Fits (B : FlagBasis L) (z w : L) : Prop :=
  B.a * (w*z+z⁻¹) = B.b * (w+1)

theorem advance {B : FlagBasis L} {z w : L} (hz : z ≠ 0) (h : B.Fits z w) :
    (B.step (z+z⁻¹)).Fits z (w*z^2) := by
  unfold Fits at *
  simp only [step]
  field_simp
  field_simp at h
  linear_combination z * h

theorem frame_fits {t : R} (ht : t^2 = 3) (f : R →+* L) {z : L}
    (hz : z ≠ 0) (he : f t = z + z⁻¹) (j : ℕ) :
    ((frame t ht j).map f).Fits z (z^j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [frame,map,Fits,he,map_ofNat]; ring
  | one =>
    simp only [frame,map,Fits,map_one,map_sub,he,pow_one]
    field_simp
    ring
  | more j ih _ =>
    rw [pow_add]
    have h := advance hz ih
    simpa only [Fits,map,step,frame,map_sub,map_mul,he] using h

end FlagBasis
namespace Radicals
variable {t : ℚ} {E L : Type*} [Field E] [NumberField E] [Field L]
  (r : Radicals t E)

def atRoot {w : E} (hw : w^12=1) : FlagBasis (𝓞 r.coeff) :=
  FlagBasis.frame r.alpha r.alpha_sq (r.prim.eq_pow_of_pow_eq_one hw).choose

theorem fits_of_map {w : E} (hw : w^12=1) (f : 𝓞 r.coeff →+* L) (ι : E →+* L)
    (k : ℕ) (he : f r.alpha = (ι r.z)^k + ((ι r.z)^k)⁻¹) :
    ((r.atRoot hw).map f).Fits ((ι r.z)^k) ((ι w)^k) := by
  have hw' := (r.prim.eq_pow_of_pow_eq_one hw).choose_spec.2
  have hz := pow_ne_zero k (map_ne_zero ι |>.mpr (r.prim.ne_zero (by decide)))
  unfold atRoot
  have h := FlagBasis.frame_fits r.alpha_sq f hz he (r.prim.eq_pow_of_pow_eq_one hw).choose
  have eq : (ι r.z)^(r.prim.eq_pow_of_pow_eq_one hw).choose = ι w := by rw [← map_pow,hw']
  rw [← pow_mul,mul_comm k,pow_mul,eq] at h
  exact h

theorem branch_fits [CharZero L] [IsAlgClosed L] (ι : E →+* L) {w : E} (hw : w^12=1) (b : Bool) :
    ((r.atRoot hw).map ((r.branch ι b).comp (algebraMap (𝓞 r.coeff) r.coeff))).Fits
      ((ι r.z)^power b) ((ι w)^power b) := by
  apply r.fits_of_map hw _ ι (power b)
  change r.branch ι b r.alpha = _
  rw [r.branch_apply,map_add,map_inv₀,map_pow]

#print axioms branch_fits
end Radicals
end ErdosWoods.Comparison.Orders
