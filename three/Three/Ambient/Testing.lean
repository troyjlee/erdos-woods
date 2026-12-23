import Three.Ambient.GridValues

/-! # The three concrete orders on the ambient polynomial ring -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Blocks (Slot)

open WittVector
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a b : Point p K} {P : RingAt K}

variable {J : Type} {g : J → Point p K} {w : Slot → ℕ}

def originSet : Finset Axis := {.r,.v}
def flagSet : Finset Axis := {.W}

def tests (g : J → Point p K) : Tests (RingAt K) where
  deg := cost K (standard p)
  grid := allOrders (fun j => translated Finset.univ (g j))
  origin := translated originSet (0 : Point p K)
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
  change Small _ (WittVector.map (translate a) (eqMain w (point p K)))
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
  · rw [grid_order]
    intro j
    change (order K (standard p)).ge p (translate (g j) (eqRepeat w (point p K)))
    rw [repeat_map]
    exact repeat_order (h j)
  · rw [grid_order]
    intro j
    change (order K (standard p)).ge p (translate (g j) (eqUnit (point p K)))
    rw [unit_map]
    exact unit_order (h j)
  · change (translated originSet (0:Point p K)).ge 1 (lo (point p K .r))
    rw [lo_point]
    exact local_zero K p (fst .r) (by decide)
  · change (translated originSet (0:Point p K)).ge p (hi (point p K .r))
    rw [hi_point p K .r rfl]
    exact local_zero K p (snd .r rfl) (by decide)
  · change (translated originSet (0:Point p K)).ge p (lo (point p K .v))
    rw [lo_point]
    exact local_zero K p (fst .v) (by decide)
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
theorem exclude_at {N : ℕ} (data : Blocks.Data N) (hn : 2 ≤ N) {L : ℝ}
    (big : 4294967296 ≤ L) (hp : 32768 ≤ p) (avoid : ¬p ∣ Blocks.cubic N)
    (h : ∀ j, OnGraph (Blocks.weight data.row) (g j))
    (nz : lo (a .s) ≠ 0) (ratio : lo (a .y) = lo (a .s)^55 * (N:K))
    (r : a .r = 0) (v : a .v = 0)
    (grid : UpperTest p L (25*e) (tests g).deg (tests g).grid (atPoint a))
    (cmp : Comparison p L (density data) (tests g) (cost K (tau p))
      (translated flagSet a) (atPoint a)) : False := by
  have origin : ∀ P, (tests g).origin.ge 1 P → atPoint a P = 0 := by
    intro P t
    apply vanishing (T:=originSet) (a:=0) t
    intro i hi
    simp only [originSet,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · rw [r,Pi.zero_apply]
    rw [v,Pi.zero_apply]
  refine Threshold.exclude (K:=K) (f:=C) data hn big hp avoid
    (plain p K) (weights p K) (cost_const _) (cost_const _) (dom p K)
    (local_tests h) ?_ ?_ grid origin (fun _ u => at_target u) cmp
  · change atPoint a (lo (point p K .s)) ≠ 0
    rwa [at_low]
  change atPoint a (lo (point p K .y)) = atPoint a (lo (point p K .s))^55 * (N:K)
  rwa [at_low,at_low]

#print axioms local_tests
#print axioms exclude_at
end ErdosWoods.Three.Ambient
