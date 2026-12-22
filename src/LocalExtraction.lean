import LocalPolynomials

/-!
# The exceptional-prime common factors

Each such factor is credited once on its marked band. At positive
weight the transverse coordinate still has the stated contact after
this extraction, including the half-unit at three.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
variable {p e : ℕ} [hp : Fact p.Prime] {s : Size} {x : Slot} {q : Ratio}

def saved (p e : ℕ) (x : Slot) : ℝ :=
  if e = 0 ∨ 5 ≤ p then 0 else (extraction x.mark p e : ℝ)

theorem saved_main (p e : ℕ) : saved p e Size.mainSlot = 0 := by
  unfold saved extraction
  split_ifs <;> first | rfl | norm_num [show Size.mainSlot.mark.s21 = 0 by decide,
    show Size.mainSlot.mark.s22 = 0 by decide,show Size.mainSlot.mark.s23 = 0 by decide,
    show Size.mainSlot.mark.s24 = 0 by decide,show Size.mainSlot.mark.s31 = 0 by decide,
    show Size.mainSlot.mark.s32 = 0 by decide]

theorem common_measured (hx : x ∈ s.slots) (hq : q.Primitive)
    (he : 0 < q.z.factorization p) :
    let d := saved p (q.z.factorization p) x
    VBound p (x.direct (q.value:PadicAlgCl p)) d ∧
      VBound p (x.reversed (q.value:PadicAlgCl p)) d := by
  dsimp only [saved]
  have hval := (unit_value hq he).bound
  split
  · exact mark_integral x hval
  next hn =>
    have hs : p = 2 ∨ p = 3 := by
      rcases small_or_large hp.out with h|h|h <;> omega
    exact common_mark hx hs he hval (difference hq he).bound

theorem high_two {u : PadicAlgCl 2} (hx : x ∈ s.slots)
    (hw : 0 < effWeight 2 e) (hu : VBound 2 u 0) (hc : VBound 2 (u-1) (depth 2 e)) :
    VBound 2 (x.residue u) (saved 2 e x + x.order*effWeight 2 e + 1) := by
  have h4 := positive_two hw
  have hi : (2:AlgInt 2)^(e-2) ∣ ofBound hu - 1 := by
    rw [← Nat.cast_ofNat (R:=AlgInt 2) (n:=2),power_iff,map_sub,map_one,incl_ofBound,
      Nat.cast_sub (by omega)]
    simpa [depth,twelve] using hc
  have h := Slot.contact_two hx h4 hi
  rw [← Nat.cast_ofNat (R:=AlgInt 2) (n:=2),residue_iff,incl_ofBound] at h
  have hs : saved 2 e x = (x.mark.s24:ℝ) := by
    simp [saved,extraction,show e ≠ 0 by omega,show e ≠ 1 by omega,show e ≠ 2 by omega,
      show e ≠ 3 by omega]
  have hh : effWeight 2 e = (e:ℝ)-3 := by
    simp [effWeight,deficit,min_eq_right (by omega : 3 ≤ e)]
  rw [hs,hh]
  convert h using 1
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring

theorem high_three {u : PadicAlgCl 3} (hx : x ∈ s.slots)
    (hw : 0 < effWeight 3 e) (hu : VBound 3 u 0) (hc : VBound 3 (u-1) (depth 3 e)) :
    VBound 3 (x.residue u) (saved 3 e x + x.order*effWeight 3 e + 1/2) := by
  have h2 := positive_three hw
  have hi : (3:AlgInt 3)^(e-1) ∣ ofBound hu - 1 := by
    rw [← Nat.cast_ofNat (R:=AlgInt 3) (n:=3),power_iff,map_sub,map_one,incl_ofBound,
      Nat.cast_sub (by omega)]
    simpa [depth,twelve] using hc
  have h := Slot.contact_three hx h2 hi
  rw [← Nat.cast_ofNat (R:=AlgInt 3) (n:=3),residue_iff,incl_ofBound] at h
  have hs : saved 3 e x = (x.mark.s32:ℝ) := by
    simp [saved,extraction,show e ≠ 0 by omega,show e ≠ 1 by omega]
  have hh : effWeight 3 e = (e:ℝ)-3/2 := by
    have hq : (3:ℚ)/2 ≤ e := by
      have hq : (2:ℚ) ≤ e := by exact_mod_cast h2
      linarith
    simp [effWeight,deficit,min_eq_right hq]
  rw [hs,hh]
  convert h using 1
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
  unfold Slot.order
  push_cast
  ring

theorem after_extraction {u : PadicAlgCl p} (hx : x ∈ s.slots)
    (hw : 0 < effWeight p e) (hu : VBound p u 0) (hc : VBound p (u-1) (depth p e)) :
    VBound p (x.residue u) (saved p e x + x.order*effWeight p e) := by
  rcases small_or_large hp.out with rfl|rfl|hl
  · exact (high_two hx hw hu hc).mono (by linarith)
  · exact (high_three hx hw hu hc).mono (by linarith)
  simp only [saved,hl,or_true,↓reduceIte,zero_add,effWeight_large hl]
  exact high hx hu (by simpa [depth,twelve,show p ≠ 2 by omega,show p ≠ 3 by omega] using hc)

#print axioms after_extraction
end ErdosWoods.Comparison.Orders.Local
