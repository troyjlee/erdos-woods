import LocalPlace
import RelativeShared

/-!
# The certified divisibilities as valuation bounds

Evaluate in the integral subring of the algebraic closure of ℚ_p.
This transports the Taylor certificates through the actual local
embedding, before passing to the completion to read the prism.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith.Local
  (integers dvd_iff_norm_le norm_p_integers)
open ErdosWoods.Comparison.Four.Spectral
variable {p e : ℕ} [hp : Fact p.Prime] {s : Size} {x : Slot}

abbrev AlgInt (p : ℕ) [Fact p.Prime] := integers (PadicAlgCl p)

def incl (p : ℕ) [Fact p.Prime] : AlgInt p →+* PadicAlgCl p :=
  (integers (PadicAlgCl p)).subtype

def ofBound {a : PadicAlgCl p} (h : VBound p a 0) : AlgInt p :=
  ⟨a,by rw [VBound,neg_zero,Real.rpow_zero] at h; exact h⟩

@[simp] theorem incl_ofBound {a : PadicAlgCl p} (h : VBound p a 0) :
    incl p (ofBound h) = a := rfl

theorem power_iff (a : AlgInt p) (n : ℕ) :
    (p:AlgInt p)^n ∣ a ↔ VBound p (incl p a) n := by
  rw [dvd_iff_norm_le,norm_pow,norm_p_integers,inv_pow,VBound,Real.rpow_neg (by positivity),
    Real.rpow_natCast]
  rfl

theorem integral_incl (a : AlgInt p) : VBound p (incl p a) 0 := by
  rw [VBound,neg_zero,Real.rpow_zero]
  exact a.prop

theorem mark_integral (x : Slot) {t : PadicAlgCl p} (ht : VBound p t 0) :
    VBound p (x.direct t) 0 ∧ VBound p (x.reversed t) 0 := by
  simpa only [Slot.map_direct,Slot.map_reversed,incl_ofBound] using
    And.intro (integral_incl (x.direct (ofBound ht))) (integral_incl (x.reversed (ofBound ht)))

theorem common_mark {t : PadicAlgCl p} (hx : x ∈ s.slots)
    (h : p = 2 ∨ p = 3) (he : 0 < e) (ht : VBound p t 0) (hc : VBound p (t-1) e) :
    VBound p (x.direct t) (extraction x.mark p e) ∧
    VBound p (x.reversed t) (extraction x.mark p e) := by
  have hi : (p:AlgInt p)^e ∣ ofBound ht - 1 := by
    rwa [power_iff,map_sub,map_one,incl_ofBound]
  obtain ⟨a,b⟩ := Slot.extract hx h he hi
  rw [power_iff,Slot.map_direct,incl_ofBound] at a
  rw [power_iff,Slot.map_reversed,incl_ofBound] at b
  exact ⟨a,b⟩

theorem residue_iff (x : Slot) (a : AlgInt p) (n : ℕ) :
    (p:AlgInt p)^n ∣ x.residue a ↔ VBound p (x.residue (incl p a)) n := by
  rw [power_iff]
  simp only [Slot.residue,map_sub,map_mul,map_pow,Slot.map_direct,Slot.map_reversed]

theorem high {u : PadicAlgCl p} (hx : x ∈ s.slots) (hu : VBound p u 0)
    (hc : VBound p (u-1) e) :
    VBound p (x.residue u) ((x.order:ℝ)*e) := by
  have hi : (p:AlgInt p)^e ∣ ofBound hu - 1 := by
    rwa [power_iff,map_sub,map_one,incl_ofBound]
  have hh := (checks hx).2.1.eval hi
  rwa [residue_iff,incl_ofBound,Nat.cast_mul,mul_comm] at hh

theorem high_extra {u : PadicAlgCl p} {w : Shift}
    (hx : x ∈ s.slots) (hw : w ∈ x.shifts) (h : w.p = p)
    (he : 0 < e) (hg : x.order < w.q) (hu : VBound p u 0) (hc : VBound p (u-1) e) :
    VBound p (x.residue u) (x.order*e+1 : ℝ) := by
  have hi : (w.p:AlgInt p)^e ∣ ofBound hu - 1 := by
    rwa [h,power_iff,map_sub,map_one,incl_ofBound]
  have hh := Shift.measured_depth hx hw hg he hi
  rwa [h,residue_iff,incl_ofBound,Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_comm] at hh

#print axioms high_extra
end ErdosWoods.Comparison.Orders.Local
