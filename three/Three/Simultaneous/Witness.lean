import Three.Simultaneous.GraphTerms

/-!
# An auxiliary polynomial that pays the three orders at once

The degree with weights τ is measured after multiplication by
38500000p. In these units the S-coordinate has weights 100001 and
100001p. The Y-coordinate has 55 times the S weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open ErdosWoods.Three.Witt
variable {E : Tests R} {D : R} {m : ℕ}

open Grouped Orders Polynomial
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] [Fact p.Prime] {w : Slot → ℕ}

namespace Chart

structure Weighted (z : Chart p R) (L : Size R) : Prop where
  s : PairCost L 100001 z.s
  y : PairCost L (55*100001) z.y

variable {z : Chart p R} {L : Size R} {f : K →+* R} {P : K[X][Y]}

theorem cost (t : Weighted z L) (base : ∀ r, L.le 0 (f r))
    (ok : CanClear p (480673*p) P) :
    L.le (480673*p*100001) (body (480673*p) f z.s z.y P) := by
  refine body_cost ok L base t.s.low t.s.high t.y.low ?_
  rw [Nat.mul_left_comm]
  exact t.y.high

theorem cost_fine (t : Weighted z L) (base : ∀ r, L.le 0 (f r))
    (ok : CanClear p (24031602*p) P) :
    L.le (24031602*p*100001) (body (24031602*p) f z.s z.y P) := by
  refine body_cost ok L base t.s.low t.s.high t.y.low ?_
  rw [Nat.mul_left_comm]
  exact t.y.high

end Chart

/-- Conditions (9) and (10), packaged without the construction. -/
structure Witness (p : ℕ) (E : Tests R) (L : Size R) {F : Type*} [Field F]
    (φ : R →+* F) (A : R) : Prop where
  alive : φ A ≠ 0
  ordinary : E.deg.le (480673*p) A
  weighted : L.le (480673*p*100001) A
  terms : Pieces E (1481225*p) (4999*p) A

structure WitnessFine (p : ℕ) (E : Tests R) (L : Size R) {F : Type*} [Field F]
    (φ : R →+* F) (A : R) : Prop where
  alive : φ A ≠ 0
  ordinary : E.deg.le (24031602*p) A
  weighted : L.le (24031602*p*100001) A
  terms : Pieces E (74046637*p) (249999*p) A

namespace Chart
variable [CharP K p] [CharP R p] [IsDomain R] {z : Chart p R}
variable {L : Size R} {f : K →+* R} {F : Type*} [Field F] {φ : R →+* F}

/-- Only the first coordinates of S and Y are prescribed at the target. -/
theorem witness (hp : 32768 ≤ p) (pos : ∀ i, 1 ≤ w i) (budget : (∑ i, w i) ≤ 30)
    (c : Costs z E.deg) (t : Local z w E) (r : Weighted z L)
    (base : ∀ a, E.deg.le 0 (f a)) (other : ∀ a, L.le 0 (f a))
    (nz : φ (lo z.s) ≠ 0) {x : K} (ratio : φ (lo z.y) = φ (lo z.s)^55 * (φ.comp f) x)
    (outside : (Cubic.form K).eval x ≠ 0) :
    ∃ A : R, Witness p E L φ A := by
  obtain ⟨P,small,unit,rep⟩ := Cubic.scaled (p:=p) (by omega) outside
  have ok := first_bill hp small
  have nonzero : lo z.s ≠ 0 := fun e => nz (e ▸ map_zero φ)
  refine ⟨body (480673*p) f z.s z.y P,?_,?_,cost r other ok,
    terms c t pos budget nonzero base ok rep⟩
  · rw [body_at φ ok unit nz ratio]
    exact pow_ne_zero _ nz
  exact body_plain ok E.deg base c.s.low (by simpa only [mul_one] using c.s.high)
    c.y.low (by simpa only [mul_one] using c.y.high)

theorem witness_fine (hp : 1073741824 ≤ p) (pos : ∀ i, 1 ≤ w i) (budget : (∑ i, w i) ≤ 30)
    (c : Costs z E.deg) (t : Local z w E) (r : Weighted z L)
    (base : ∀ a, E.deg.le 0 (f a)) (other : ∀ a, L.le 0 (f a))
    (nz : φ (lo z.s) ≠ 0) {x : K} (ratio : φ (lo z.y) = φ (lo z.s)^55 * (φ.comp f) x)
    (outside : (Cubic.form K).eval x ≠ 0) :
    ∃ A : R, WitnessFine p E L φ A := by
  obtain ⟨P,small,unit,rep⟩ := Cubic.scaled_fine (p:=p) (by omega) outside
  have ok := first_bill_fine hp small
  have nonzero : lo z.s ≠ 0 := fun e => nz (e ▸ map_zero φ)
  refine ⟨body (24031602*p) f z.s z.y P,?_,?_,cost_fine r other ok,
    terms_fine c t pos budget nonzero base ok rep⟩
  · rw [body_at φ ok unit nz ratio]
    exact pow_ne_zero _ nz
  exact body_plain ok E.deg base c.s.low (by simpa only [mul_one] using c.s.high)
    c.y.low (by simpa only [mul_one] using c.y.high)

end Chart

#print axioms Chart.witness
end ErdosWoods.Three.Simultaneous
