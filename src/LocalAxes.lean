import LocalFrame
import LocalCyclotomic

/-!
# Longitudinal and transverse coordinates

The inverse flag basis sends a split row to two coordinates. The
transverse coordinate factors through A−wB with a unit multiplier.
This calculation isolates the Padé remainder from the choice of
integral basis.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.FlagBasis
open NumberField OAI.NumberTheory.Beal
variable {L : Type*} [Field L]

def along (F : FlagBasis L) (r : Fin 2 → L) : L := r 0*F.d - r 1*F.c
def across (F : FlagBasis L) (r : Fin 2 → L) : L := r 1*F.a - r 0*F.b

theorem along_identity (r : Fin 2 → L) : (identity L).along r = r 0 := by
  simp [identity,along]

theorem across_identity (r : Fin 2 → L) : (identity L).across r = r 1 := by
  simp [identity,across]

theorem along_scale (F : FlagBasis L) (r : Fin 2 → L) (c : L) :
    F.along (fun i => c*r i) = c*F.along r := by
  unfold along
  ring

theorem across_scale (F : FlagBasis L) (r : Fin 2 → L) (c : L) :
    F.across (fun i => c*r i) = c*F.across r := by
  unfold across
  ring

variable {F : FlagBasis L} {z w : L}
theorem Fits.zero (h : F.Fits z w) : F.across (flag z w) = 0 := by
  simp [across,flag,row]
  unfold Fits at h
  linear_combination h

theorem along_split (F : FlagBasis L) (z w a b : L) :
    F.along (row z a b) = b * F.along (flag z w) + (a-w*b) * (F.d-F.c*z) := by
  simp [along,flag,row]
  ring

theorem Fits.across_split (h : F.Fits z w) (a b : L) :
    F.across (row z a b) = (a-w*b) * (F.a*z-F.b) := by
  simp [across,row]
  unfold Fits at h
  linear_combination b*h

theorem Fits.product (h : F.Fits z w) :
    F.along (flag z w) * (F.a*z-F.b) = z-z⁻¹ := by
  simp [along,flag,row]
  unfold Fits at h
  linear_combination (z-z⁻¹)*F.det + (F.d-F.c*z)*h

variable {p : ℕ} [Fact p.Prime]
open Local

structure IntegralJet (F : FlagBasis (PadicAlgCl p)) : Prop where
  a : JBound F.a 0 (-delta p)
  b : JBound F.b 0 (-delta p)
  c : JBound F.c 0 (-delta p)
  d : JBound F.d 0 (-delta p)

theorem IntegralJet.advance {F : FlagBasis (PadicAlgCl p)} (h : F.IntegralJet)
    {t : PadicAlgCl p} (ht : JBound t 0 (-delta p)) : (F.step t).IntegralJet := by
  have h1 : JBound (F.b*t) 0 (-delta p) := by simpa using h.b.mul ht
  have h2 : JBound (F.d*t) 0 (-delta p) := by simpa using h.d.mul ht
  exact ⟨h.b,h1.sub h.a,h.d,h2.sub h.c⟩

theorem frame_jet {R : Type*} [CommRing R] {t : R} (ht : t^2 = 3)
    (f : R →+* PadicAlgCl p) (j : ℕ) : ((frame t ht j).map f).IntegralJet := by
  have hv : JBound (f t) 0 (-delta p) := trace_jet (by rw [← map_pow,ht,map_ofNat])
  have hnat (n : ℕ) : JBound (n : PadicAlgCl p) 0 (-delta p) :=
    (JBound.natCast n).mono le_rfl (neg_nonpos.mpr (delta_range _).1)
  induction j using Nat.twoStepInduction with
  | zero =>
    constructor <;> simp only [map,frame,map_ofNat] <;>
      first | exact hv | simpa only [Nat.cast_ofNat] using hnat 2
  | one =>
    have h1 : JBound (1 : PadicAlgCl p) 0 (-delta p) := by simpa using hnat 1
    have h0 : JBound (0 : PadicAlgCl p) 0 (-delta p) := by simpa using hnat 0
    constructor <;> simp only [map,frame,map_one,map_zero,map_sub]
    exact h1
    exact hv.sub h1
    exact h0
    exact h1
  | more j ih _ =>
    have he : (frame t ht (j+2)).map f = ((frame t ht j).map f).step (f t) := by
      simp [map,frame,step,map_mul,map_sub]
    rw [he]
    exact ih.advance hv

#print axioms Fits.across_split
#print axioms frame_jet
end ErdosWoods.Comparison.Orders.FlagBasis
