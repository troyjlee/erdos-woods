import Three.Refine.Sharp

/-!
# The polynomial tests with independent error terms

We keep the large geometric scale for all four tests. Their conclusions
do not require the arithmetic error to be the reciprocal of that scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Balance
open Simultaneous Threshold Ambient Bridge Rule
open Blocks (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}
variable {a : Data N} {len : Measure}

open MvPolynomial ErdosWoods.Three.Witt

theorem lower_at (a : Data N) (hn : 2 ≤ N) (big : 4294967296 ≤ L)
    (hp : 32768 ≤ p) (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) :
    LowerTest p L (filters p a) (cost (Closed p) (tau p)) (atPoint (goal p a q t)) := by
  obtain ⟨s,m,b⟩ := Blocks.valid a.row
  have pos : ∀ i, 1 ≤ weight a.row i := fun i => s.ge.trans (m.monotone (Fin.zero_le i))
  let φ := atPoint (goal p a q t)
  let z := chart p (Closed p)
  have nz : φ (lo z.s) ≠ 0 := by
    change atPoint (goal p a q t) (lo (point p (Closed p) .s)) ≠ 0
    rw [at_low]
    exact low_s a ht
  have val : φ (lo z.y) = φ (lo z.s)^55 * (φ.comp C) (N:Closed p) := by
    rw [map_natCast]
    change atPoint (goal p a q t) (lo (point p (Closed p) .y)) =
      atPoint (goal p a q t) (lo (point p (Closed p) .s))^55 * (N:Closed p)
    rw [at_low,at_low]
    exact ratio a q t
  have localOrders : z.Local (weight a.row) (filters p a) := local_tests (on_nodes _)
  obtain ⟨A,w⟩ := Chart.witness hp pos b (plain p (Closed p)) localOrders
    (weights p (Closed p)) (cost_const _) (cost_const _) nz val (outside (Closed p) hn avoid)
  exact Threshold.lower w big (by omega) (dom p (Closed p))

theorem tested (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p) (hl : scale ≤ L)
    (avoid : ¬p ∣ Blocks.cubic N) (ht : Inverse q p t) (data : Family p L a q t len) :
    1 ≤ len source main ∧ len source combined + len source atGoal ≤ 3*allowance := by
  have big : 4294967296 ≤ L := by
    apply le_trans _ hl
    exact_mod_cast (show 4294967296 ≤ scale by decide +kernel)
  have pl : 0 < L := by linarith only [big]
  have pp : 32768 ≤ p := le_trans (by decide +kernel : 32768 ≤ scale) hp.le
  have orig : ∀ P, (filters p a).origin.ge 1 P → atPoint (goal p a q t) P = 0 := by
    intro P h
    apply vanishing (T:=originSet) (a:=0) h
    intro i hi
    simp only [originSet,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · simp only [goal, r_zero, Pi.zero_apply]
    simp only [goal, v_zero, Pi.zero_apply]
  have grid := upper_each data pl (grid_upper a hn hq hp pl avoid ht)
  have zero := upper_orig data pl (local_upper big orig)
  have last := upper_goal data pl (local_upper big (fun _ u => at_target u))
  refine ⟨lower_rule data pl (lower_at a hn big pp avoid ht),?_⟩
  have sub : len source combined ≤ len source each + len source origin :=
    data.inf_le source each origin
  linarith only [grid,zero,last,sub]

#print axioms tested
end ErdosWoods.Three.Balance
