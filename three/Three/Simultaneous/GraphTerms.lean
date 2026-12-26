import Three.Simultaneous.Product

/-!
# The three grouped factors and their complements

Cofactor equations recover each partial derivative at the grid and the
flag. In the lower Witt coordinate the whole product is reserved.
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

structure Chart (p : ℕ) (R : Type*) where
  s : WittVector p R
  y : WittVector p R
  X : Slot → WittVector p R
  Z : Slot → R
  r : WittVector p R
  T : R
  V : R
  W : R
  v : R

namespace Chart

def diff (z : Chart p R) (w : Slot → ℕ) := norm z.s z.y - Q w z.X - z.r

def repeated (z : Chart p R) (w : Slot → ℕ) (j : Slot) := cofactor w z.X j ^ p - z.W * z.Z j

def inverse (z : Chart p R) := (lo z.s^6)^p*z.T + z.W*z.V - 1 - z.v

/-- Basic coordinate degrees in ordinary units. -/
structure Costs (z : Chart p R) (L : Size R) : Prop where
  s : PairCost L 1 z.s
  y : PairCost L 1 z.y
  X : ∀ i, PairCost L 1 (z.X i)
  Z : ∀ j, L.le p (z.Z j)
  r : PairCost L 1 z.r
  T : L.le p z.T
  V : L.le p z.V
  W : L.le p z.W
  v : L.le p z.v

/-- The only input on orders at the three loci. -/
structure Local (z : Chart p R) (w : Slot → ℕ) (E : Tests R) : Prop where
  grid_low : E.grid.ge 1 (lo (z.diff w))
  grid_high : E.grid.ge p (hi (z.diff w))
  grid_repeated : ∀ j, E.grid.ge p (z.repeated w j)
  grid_inverse : E.grid.ge p z.inverse
  origin_low : E.origin.ge 1 (lo z.r)
  origin_high : E.origin.ge p (hi z.r)
  origin_v : E.origin.ge p z.v
  flag : E.flag.ge p z.W

variable {z : Chart p R}

theorem parts (c : Costs z E.deg) (t : Local z w E) (pos : ∀ i, 1 ≤ w i)
    (budget : (∑ i, w i) ≤ 30) (j : Slot) :
    Pieces E (p*29) p (cofactor w z.X j ^ p) := by
  have d := E.deg.pow (cofactor_size c.X pos budget j) p
  have up := E.deg.mono (E.deg.mul c.W (c.Z j)) (show p+p ≤ p*29 by omega)
  have a := Pieces.grid (E:=E) (E.deg.sub d up) (t.grid_repeated j)
  have b := Pieces.flag (E:=E) up (E.flag.mono (E.flag.mul t.flag (E.flag.trivial _)) le_rfl)
  simpa only [repeated,sub_add_cancel] using a.add b

theorem recover (c : Costs z E.deg) (t : Local z w E) (pos : ∀ i, 1 ≤ w i)
    (budget : (∑ i, w i) ≤ 30) :
    Pieces E (p*30) p (lo (Q w z.X) ^ p) := by
  rw [low_decompose (pos 0),mul_pow]
  exact ((parts c t pos budget 0).mul (.small (E.deg.pow (c.X 0).low p))).mono (by omega) (by omega)

variable [CharP R p]

theorem both (c : Costs z E.deg) (t : Local z w E) (pos : ∀ i, 1 ≤ w i)
    (budget : (∑ i, w i) ≤ 30) :
    Ready E (lo (Q w z.X)) 30 111 (norm z.s z.y) := by
  have a := PairCost.gap c.s c.y ((Q_size c.X budget).mono (by decide)) c.r
  exact Ready.combine (Q_ready c.X (parts c t pos budget))
    (.origin c.r.low c.r.high t.origin_low t.origin_high)
    (.grid a.low a.high t.grid_low t.grid_high)

variable [IsDomain R] {P : K[X][Y]} {f : K →+* R}

/-- Equation (10) with integral weights. The bound on each individual
summand is 1481225 in normalized units. -/
theorem terms (c : Costs z E.deg) (t : Local z w E) (pos : ∀ i, 1 ≤ w i)
    (budget : (∑ i, w i) ≤ 30) (nz : lo z.s ≠ 0) (base : ∀ r, E.deg.le 0 (f r))
    (ok : CanClear p (480673*p) P)
    (rep : Expansion p (8541*p) 5000 (Cubic.first K p) (Cubic.second K p) P) :
    Pieces E (1481225*p) (4999*p) (body (480673*p) f z.s z.y P) := by
  have s : E.deg.le p (hi z.s) := by simpa only [mul_one] using c.s.high
  have y : E.deg.le p (hi z.y) := by simpa only [mul_one] using c.y.high
  obtain ⟨a,b⟩ := (both c t pos budget).numerator c.s.low s
  have main := simultaneous nz base c.s.low s c.y.low y ok rep a b
    (Q_size c.X budget).low (recover c t pos budget)
  have step := inverse_step (E.deg.mono (E.deg.pow c.s.low 6) (by omega)) c.T c.V c.W t.flag c.v t.origin_v t.grid_inverse
  exact Pieces.remove_fixed c.s.low c.T (body_plain ok E.deg base c.s.low s c.y.low y)
    main step (by ring)

theorem terms_fine (c : Costs z E.deg) (t : Local z w E) (pos : ∀ i, 1 ≤ w i)
    (budget : (∑ i, w i) ≤ 30) (nz : lo z.s ≠ 0) (base : ∀ r, E.deg.le 0 (f r))
    (ok : CanClear p (24031602*p) P)
    (rep : Expansion p (426815*p) 250000 (Cubic.first K p) (Cubic.second K p) P) :
    Pieces E (74046637*p) (249999*p) (body (24031602*p) f z.s z.y P) := by
  have s : E.deg.le p (hi z.s) := by simpa only [mul_one] using c.s.high
  have y : E.deg.le p (hi z.y) := by simpa only [mul_one] using c.y.high
  obtain ⟨a,b⟩ := (both c t pos budget).numerator c.s.low s
  have main := simultaneous_fine nz base c.s.low s c.y.low y ok rep a b
    (Q_size c.X budget).low (recover c t pos budget)
  have step := inverse_step (E.deg.mono (E.deg.pow c.s.low 6) (by omega)) c.T c.V c.W t.flag c.v t.origin_v t.grid_inverse
  exact Pieces.remove_fixed_fine c.s.low c.T (body_plain ok E.deg base c.s.low s c.y.low y)
    main step (by ring)

end Chart
#print axioms Chart.terms
end ErdosWoods.Three.Simultaneous
