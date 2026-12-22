module

public import Grid.Comparison.SixExpansion
public import Grid.Comparison.SixTaylorChecks
public import Grid.Comparison.SixSavings
import Mathlib.Tactic.Linarith

/-!
# Divisibility of the evaluated marks

The principal twelfth root is written u. For ordinary primes the Taylor
cancellation alone gives the full contact. At 2 and 3 the congruences on
the following coefficients give the additional powers needed to retain
contact after a common scalar is removed.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset

variable {R : Type*} [CommRing R] {p b e n j c : ℕ}

theorem power_term {z w : R} (hz : (p:R)^(n-e*j) ∣ z) (hw : (p:R)^e ∣ w) :
    (p:R)^n ∣ z*w^j := by
  refine (pow_dvd_pow (p:R) (show n ≤ n-e*j+e*j by omega)).trans ?_
  rw [pow_add,pow_mul]
  exact mul_dvd_mul hz (pow_dvd_pow_of_dvd hw j)

theorem cast_power {m : ℕ} (h : p^n ∣ m) : (p:R)^n ∣ m := by
  simpa using (map_dvd (Nat.castRingHom R) h)

theorem cast_difference {l r : ℕ} (h : l ≡ r [MOD p^n]) :
    (p:R)^n ∣ (l:R)-r := by
  simpa using (map_dvd (Int.castRingHom R) h.symm.dvd)

namespace Slot

variable {x : Slot} {t u : R}

theorem common.eval (h : x.common p e n) (ht : (p:R)^e ∣ t-1) :
    (p:R)^n ∣ x.direct t ∧ (p:R)^n ∣ x.reversed t := by
  rw [expand_direct,expand_reversed]
  constructor
  · apply dvd_sum
    intro j hj
    exact power_term (cast_power (h j (List.mem_range.mpr (mem_range.mp hj))).1) ht
  apply dvd_sum
  intro j hj
  exact power_term (cast_power (h j (List.mem_range.mpr (mem_range.mp hj))).2) ht

theorem vanishes.eval (h : x.vanishes) (hu : (p:R)^c ∣ u-1) :
    (p:R)^(c*x.order) ∣ x.residue u := by
  rw [expand_residue]
  apply dvd_sum
  intro j _
  by_cases hj : j < x.order
  · rw [h j (List.mem_range.mpr hj),sub_self,zero_mul]
    exact dvd_zero _
  refine dvd_mul_of_dvd_right ?_ _
  rw [pow_mul]
  exact (pow_dvd_pow_of_dvd hu _).trans (pow_dvd_pow _ (le_of_not_gt hj))

theorem extra.eval (h : x.extra p b n) (v : x.vanishes)
    (hu : (p:R)^c ∣ u-1) (hc : b ≤ c) :
    (p:R)^(c*x.order + (n-b*x.i)) ∣ x.residue u := by
  rw [expand_residue]
  apply dvd_sum
  intro j _
  by_cases hj : j < x.order
  · rw [v j (List.mem_range.mpr hj),sub_self,zero_mul]
    exact dvd_zero _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
  have hcoeff : (p:R)^(n-b*x.i-b*d) ∣ (x.high (x.order+d):R)-x.low (x.order+d) := by
    by_cases hd : d < x.i+2
    · exact cast_difference (h.2 d (List.mem_range.mpr hd))
    have hi := (h.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b (le_of_not_gt hd)) _))
    rw [show n-b*x.i-b*d = 0 by omega,pow_zero]
    exact one_dvd _
  apply power_term _ hu
  refine (pow_dvd_pow _ ?_).trans hcoeff
  have cmp := Nat.mul_le_mul_right d hc
  rw [Nat.mul_add]
  omega

theorem extract {s : Size} (hx : x ∈ s.slots) (hp : p = 2 ∨ p = 3)
    (he : 0 < e) (ht : (p:R)^e ∣ t-1) :
    (p:R)^(extraction x.mark p e) ∣ x.direct t ∧
    (p:R)^(extraction x.mark p e) ∣ x.reversed t := by
  obtain ⟨a,b,c,d,f,g⟩ := (checks hx).2.2.1
  rcases hp with rfl|rfl
  · simp only [extraction,↓reduceIte]
    split
    · subst e; exact a.eval ht
    split
    · subst e; exact b.eval ht
    split
    · subst e; exact c.eval ht
    exact d.eval ((pow_dvd_pow _ (by omega : 4 ≤ e)).trans ht)
  simp only [extraction,show (3:ℕ) ≠ 2 by decide,↓reduceIte]
  split
  · subst e; exact f.eval ht
  exact g.eval ((pow_dvd_pow _ (by omega : 2 ≤ e)).trans ht)

/-- At 2 the surplus after extraction is at least one. -/
theorem contact_two {s : Size} (hx : x ∈ s.slots) (he : 4 ≤ e)
    (hu : (2:R)^(e-2) ∣ u-1) :
    (2:R)^(x.mark.s24 + (e-3)*x.order + 1) ∣ x.residue u := by
  have h := checks hx
  have hv : ((2:ℕ):R)^(e-2) ∣ u-1 := by simpa using hu
  have hc := h.2.2.2.1.eval h.2.1 hv (by omega)
  rw [Nat.cast_ofNat] at hc
  refine (pow_dvd_pow _ ?_).trans hc
  rw [show e-2 = e-3+1 by omega, Nat.add_mul,one_mul]
  unfold order
  omega

/-- At 3 the retained exponent exceeds (e-3/2) C_i by at least 1/2. -/
theorem contact_three {s : Size} (hx : x ∈ s.slots) (he : 2 ≤ e)
    (hu : (3:R)^(e-1) ∣ u-1) :
    (3:R)^(x.mark.s32 + (e-2)*x.order + (x.i+1)) ∣ x.residue u := by
  have h := checks hx
  have hv : ((3:ℕ):R)^(e-1) ∣ u-1 := by simpa using hu
  have hc := h.2.2.2.2.eval h.2.1 hv (by omega)
  rw [Nat.cast_ofNat] at hc
  refine (pow_dvd_pow _ ?_).trans hc
  rw [show e-1 = e-2+1 by omega, Nat.add_mul,one_mul]
  unfold order
  omega

#print axioms extract
#print axioms contact_two
#print axioms contact_three
end Slot
end ErdosWoods.Comparison.Four.Spectral
