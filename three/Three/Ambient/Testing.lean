import Three.Ambient.GridValues

/-! # The three concrete orders on the ambient polynomial ring -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Grouped (Slot)

open WittVector
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a b : Point p K} {P : RingAt K}

variable {J : Type} {g : J → Point p K} {w : Slot → ℕ}

/-- The residuals r and v vanish identically on the parametrized nodes.
A positive-order condition on their empty coordinate set forces zero. -/
def residualOrder (R : Type) [CommRing R] : Order R where
  ge n x := n = 0 ∨ x = 0
  trivial _ := .inl rfl
  zero _ := .inr rfl
  neg := by rintro n x (h|h); exact .inl h; simp [h]
  add := by
    rintro n x y (h|h) (k|k)
    · exact .inl h
    · exact .inl h
    · exact .inl k
    simp [h,k]
  mul := by
    rintro n m x y (h|h) (k|k) <;> simp [h,k]
  mono := by rintro n m x (h|h) hm; exact .inl (by omega); exact .inr h

def flagSet : Finset Axis := {.W}

def tests (g : J → Point p K) : Tests (RingAt K) where
  deg := cost K (standard p)
  grid := allOrders (fun j => translated Finset.univ (g j))
  origin := residualOrder _
  flag := translated flagSet (0 : Point p K)

theorem all_weights (p : ℕ) : onSet p Finset.univ = standard p := by
  funext j;simp [onSet]

theorem grid_order (P : RingAt K) (n : ℕ) :
    (tests g).grid.ge n P ↔ ∀ j, (order K (standard p)).ge n (translate (g j) P) := by
  change (∀ j, (order K (onSet p Finset.univ)).ge n (translate (g j) P)) ↔ _
  rw [all_weights]

variable [CharP K p]

theorem low_high (h : OnGraph w a) :
    Small (order K (standard p)) (WittVector.map (translate a) ((chart p K).diff w)) := by
  have hx : (chart p K).diff w = eqMain w (point p K) := sub_zero _
  rw [hx]
  rw [main_map]
  exact main_order h

theorem local_tests (h : ∀ j, OnGraph w (g j)) : (chart p K).Local w (tests g) := by
  constructor
  · rw [grid_order]
    intro j
    rw [← lo_map]
    exact (low_high (h j)).low
  · rw [grid_order]
    intro j
    rw [← hi_map]
    exact (low_high (h j)).high
  · intro i; rw [grid_order]
    intro j
    change (order K (standard p)).ge p (translate (g j) (eqRepeat w (point p K) i))
    rw [repeat_map]
    exact repeat_order (h j) i
  · rw [grid_order]
    intro j
    have hx : (chart p K).inverse = eqUnit (point p K) := sub_zero _
    rw [hx]
    rw [unit_map]
    exact unit_order (h j)
  · show (residualOrder _).ge 1 (lo (0 : WittVector p (RingAt K)))
    rw [map_zero]
    exact Order.zero _ _
  · show (residualOrder _).ge p (hi (0 : WittVector p (RingAt K)))
    rw [hi_zero]
    exact Order.zero _ _
  · exact Order.zero _ _
  · change (translated flagSet (0:Point p K)).ge p (lo (point p K .W))
    rw [lo_point]
    exact local_zero K p (fst .W) (by decide)

omit [CharP K p] in
theorem at_low (a : Point p K) (i : Axis) :
    atPoint a (lo (point p K i)) = lo (a i) := by
  rw [lo_point,atPoint_X,lo_eq]
  rfl

open Threshold

/-- Reduction with genuine Witt translations. The only external inputs
left at this level are propagation on the grid and the length comparison. -/
theorem exclude_at {N : ℕ} (data : Grouped.Data N) (hn : 2 ≤ N) {L : ℝ}
    (big : 1152921504606846976 ≤ L) (hp : 1152921504606846976 ≤ p) (avoid : ¬p ∣ Grouped.cubic N)
    (h : ∀ j, OnGraph (Grouped.weight data.row) (g j))
    (nz : lo (a .s) ≠ 0) (ratio : lo (a .y) = lo (a .s)^43 * (N:K))
    (grid : UpperTest p L (11*e) (tests g).deg (tests g).grid (atPoint a))
    (cmp : Comparison p L (density data) (tests g) (cost K (tau p))
      (translated flagSet a) (atPoint a)) : False := by
  have origin : ∀ P, (tests g).origin.ge 1 P → atPoint a P = 0 := by
    intro P t
    have hz : P = 0 := t.resolve_left (by decide)
    rw [hz,map_zero]
  refine Threshold.exclude (K:=K) (f:=C) data hn big hp avoid
    (plain p K) (weights p K) (cost_const _) (cost_const _) (dom p K)
    (local_tests h) ?_ ?_ grid origin (fun _ u => at_target u) cmp
  · change atPoint a (lo (point p K .s)) ≠ 0
    rwa [at_low]
  change atPoint a (lo (point p K .y)) = atPoint a (lo (point p K .s))^43 * (N:K)
  rwa [at_low,at_low]

#print axioms local_tests
#print axioms exclude_at
end ErdosWoods.Three.Ambient
