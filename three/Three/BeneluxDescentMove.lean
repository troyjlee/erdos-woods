import Three.BeneluxDescentFrame

/-!
# The two simultaneous conditions after descent

The central cubic gcd divides |W-E|. The other column contributes a
coprime factor to W+2E. An exact cube on a matching pair forces the
exceptional lower orientation of (2,8).
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

def keep (x y : ℕ) := (high x y).gcd ((x.gcd y)^2)

theorem keep_pos {x y : ℕ} (hx : 0 < x) : 0 < keep x y :=
  Nat.gcd_pos_of_pos_right _ (Nat.pow_pos (Nat.gcd_pos_of_pos_left y hx))

theorem Centre.ne {x y L W E : ℕ} (c : Centre x y L W E) (h : x^3 ≠ y) : W ≠ E := by
  intro d
  have f := c.first
  rw [d,c.second] at f
  exact h f.symm

theorem upper_ne {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors) :
    base a b * upperLow a b ≠ gap a b / upperG a b := by
  apply (upper_centre lt).ne
  intro eq
  have d := (dependent_classification (i:=1) (m:=3) (n:=1) ha lt
    left.symm.subset right.symm.subset (by decide) (.inl (by decide)) (by simpa)).1
  exact (Nat.pow_lt_pow_right (by omega : 1 < a+1) (by decide : 2<3)).ne (d.symm.trans eq.symm)

theorem lower_eq {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (same : base a b * lowerLow a b = gap a b / lowerG a b) : a = 2 ∧ b = 8 := by
  have eq : a^3 = b := of_not_not (fun bad => (lower_centre ha lt).ne bad same)
  have d := (dependent_classification (i:=0) (m:=3) (n:=1) (by omega : 0<a) lt
    left.symm.subset right.symm.subset (by decide) (.inl (by decide)) (by simpa)).1
  have e : a=2 := by
    by_contra bad
    have t := Nat.mul_pos (Nat.mul_pos (show 0<a by omega) (show 0<a+1 by omega))
      (show 0<a-2 by omega)
    nlinarith [congrArg (fun u => a*(a+1)*u) (Nat.sub_add_cancel ha)]
  subst a
  exact ⟨rfl,eq.symm⟩

theorem upper_move {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    let W := base a b * upperLow a b
    let E := gap a b / upperG a b
    keep (a+1) (b+1) ∣ spread W E ∧ used a b ∣ W + 2*E := by
  intro W E
  constructor
  · unfold keep
    rw [(upper_centre lt).compression (by omega)]
    exact Nat.gcd_dvd_right _ _
  · have d : used a b ∣ base a b + gap a b := by
      unfold used
      rw [(shifts ha lt).1]
      exact Nat.gcd_dvd_right _ _
    have dv : used a b ∣ a := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dv E)).mpr
    calc used a b ∣ (base a b + gap a b)*upperLow a b := dvd_mul_of_dvd_left d _
         _ = W + (upperG a b * upperLow a b)*E := by
           have hh : upperG a b * E = gap a b := upper_factor _ _
           dsimp only [W]
           rw [add_mul, mul_right_comm (upperG a b), hh]
         _ = W + 2*E + a*E := by
           rw [show upperG a b * upperLow a b = a+2 from part_mul _ _]
           ring

theorem lower_move {a b : ℕ} (ha : 1 < a) (lt : a < b) :
    let W := base a b * lowerLow a b
    let E := gap a b / lowerG a b
    keep a b ∣ spread W E ∧ used (a+1) (b+1) ∣ W + 2*E := by
  intro W E
  constructor
  · unfold keep
    rw [(lower_centre ha lt).compression (by omega)]
    exact Nat.gcd_dvd_right _ _
  · let B := used (a+1) (b+1)
    have d : B ∣ distance a b := by
      unfold B used
      rw [(shifts (by omega : 0 < a) lt).2]
      exact Nat.gcd_dvd_right _ _
    have h : base a b ≡ gap a b [MOD B] := by
      unfold distance at d
      rcases le_total (base a b) (gap a b) with q|q
      · rw [Nat.sub_eq_zero_of_le q,zero_add] at d
        exact (Nat.modEq_iff_dvd' q).mpr d
      · rw [Nat.sub_eq_zero_of_le q,add_zero] at d
        exact ((Nat.modEq_iff_dvd' q).mpr d).symm
    have e : gap a b * lowerLow a b + 2 * E = (a+1)*E := by
      have hh : lowerG a b * E = gap a b := lower_factor ha lt
      rw [←hh, mul_right_comm, show lowerG a b * lowerLow a b = a-1 from part_mul _ _,
        ←add_mul, show a-1+2=a+1 by omega]
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((h.mul_right (lowerLow a b)).add_right (2*E)).trans
    rw [e]
    exact Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)) _)

#print axioms upper_move
#print axioms lower_move
#print axioms upper_ne
#print axioms lower_eq
end ErdosWoods.Three.Benelux.Descent
