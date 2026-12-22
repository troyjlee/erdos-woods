module

public import Grid.Comparison.SixFrobenius
public import Grid.Comparison.SixShiftChecks
import Mathlib.Tactic.Linarith

/-!
# Positive-weight shared gains

One further Taylor congruence gives the transverse coordinate a full
extra unit of valuation. The low first kernel supplies the complementary
bound for the longitudinal coordinate.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
namespace Shift
open Finset
variable {w : Shift} {x : Slot} {s : Size} {e : ℕ}

theorem selected (hx : x ∈ s.slots) (hw : w ∈ x.shifts) : w.Valid x :=
  (shift_checks hx).2 w hw

theorem Valid.improved (h : w.Valid x) (hmore : x.order < w.q) :
    x.high x.order ≡ x.low x.order [MOD w.p] := h.2.2.2.2.2.2.2.2.2 hmore

theorem Valid.cover (h : w.Valid x) {z : ℝ} (lo : x.a ≤ z) (hi : z < x.b) :
    (w.low:ℝ) ≤ z / w.q ∧ z / w.q < 12 - (w.low:ℝ) := by
  obtain ⟨_,hp,_,hl,_,A,B,_⟩ := h
  have hq : (0:ℝ) < w.q := by exact_mod_cast pow_pos hp.pos w.step
  rw [le_div_iff₀ hq,div_lt_iff₀ hq,mul_comm _ (w.q:ℝ),mul_comm _ (w.q:ℝ)]
  have hlow : w.low ≤ 12 := by omega
  have ha : (w.q:ℝ)*w.low ≤ x.a := by exact_mod_cast A
  have hb : (x.b:ℝ) ≤ (w.q:ℝ)*(12-w.low) := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=12),← Nat.cast_sub hlow]
    exact_mod_cast B
  exact ⟨ha.trans lo,hi.trans_le hb⟩

theorem measured_depth {R : Type*} [CommRing R] {u : R}
    (hx : x ∈ s.slots) (hw : w ∈ x.shifts) (ht : x.order < w.q)
    (he : 0 < e) (hu : (w.p:R)^e ∣ u-1) :
    (w.p:R)^(e*x.order + 1) ∣ x.residue u := by
  rw [Slot.expand_residue]
  apply dvd_sum
  intro j _
  rcases lt_trichotomy j x.order with h|rfl|h
  · rw [(checks hx).2.1 _ (List.mem_range.mpr h),sub_self,zero_mul]
    exact dvd_zero _
  · have hh := (selected hx hw).improved ht
    have hc : (w.p:R) ∣ (x.high x.order:R)-x.low x.order := by
      simpa using (map_dvd (Int.castRingHom R) hh.symm.dvd)
    rw [Nat.add_comm,pow_add,pow_one,pow_mul]
    exact mul_dvd_mul hc (pow_dvd_pow_of_dvd hu _)
  apply dvd_mul_of_dvd_right
  have hb : e*x.order + 1 ≤ e*j := by
    have := Nat.mul_le_mul_left e h
    rw [Nat.mul_succ] at this
    omega
  refine (pow_dvd_pow _ hb).trans ?_
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd hu _

theorem measured_min (z : ℝ) (he : 0 < e) (ht : x.order < w.q) :
    1 + min (z/2) ((x.order:ℝ)*e-z/2) ≤
      min (z/2 + min 1 ((w.q:ℝ)*e-z)) ((x.order:ℝ)*e+1-z/2) := by
  have cmp : (x.order:ℝ)*e + 1 ≤ (w.q:ℝ)*e := by
    exact_mod_cast (show x.order*e + 1 ≤ w.q*e by
      have h := Nat.mul_le_mul_right e ht
      rw [Nat.succ_mul] at h
      omega)
  have l := min_le_left (z/2) ((x.order:ℝ)*e-z/2)
  have r := min_le_right (z/2) ((x.order:ℝ)*e-z/2)
  apply le_min
  · rw [add_min (z/2)]
    exact le_min (by linarith only [l]) (by linarith only [cmp,r])
  linarith only [r]

#print axioms measured_depth
end Shift
end ErdosWoods.Comparison.Four.Spectral
