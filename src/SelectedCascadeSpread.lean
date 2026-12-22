import SelectedCascadeBounds

/-!
# Off-diagonal score allowances

A fixed score shortfall relative to the larger edge weight is harmless.
For an incoming edge of higher frequency, the difference of the two
rank offsets must cover this shortfall.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Profile Filter
namespace Ledger.Tilt

variable {N : ℕ} (z : Trajectory N)
    (γ v : Fin (N+1) → ℝ) (f : ℝ)

variable (w : Trajectory N) (δ u : Fin (N+1) → ℝ)
    (i j : Fin N)

theorem eventually_spread
    (hh : z.h = w.h) (ho : z.off - i.val = w.off - j.val)
    (hv : ∀ k, 0 < v k) {a : ℝ}
    (hne : edgeRate z i ≠ edgeRate w j)
    (hb : edgeRate z i < edgeRate w j → u j.castSucc + a ≤ v i.castSucc) :
    ∀ᶠ T in atTop, ∀ d : ℝ, 0 ≤ d →
      (path z γ v f T).edge i.succ - a ≤ d →
      (path w δ u f T).edge j.succ - a ≤ d →
      (path z γ v f T).Reaches i (path w δ u f T) j d := by
  have h₁ (T) : (path z γ v f T).level i.castSucc = (path w δ u f T).level j.castSucc := by
    simp only [path,Fin.val_castSucc,hh,ho]
  have h₂ (T) : (path z γ v f T).level i.succ = (path w δ u f T).level j.succ := by
    simp only [path,Fin.val_succ,hh]
    push_cast
    rw [← sub_sub,ho,sub_sub]
  obtain ⟨B,hB⟩ := eventually_margin z γ v f hv i
  rcases lt_or_gt_of_ne hne with h|h
  · filter_upwards [hB,w.eventually_step (sub_pos.mpr h)
      (a + B + u j.succ + γ i.succ - γ i.castSucc - δ j.succ + δ j.castSucc)]
      with T hm he
    intro d hd _ hw
    refine Flight.reverse hm (h₁ T) (h₂ T) hd ?_ ?_
    · refine le_trans ?_ hw
      change _ + u j.castSucc - v i.castSucc ≤ _
      linarith only [hb h]
    · refine le_trans ?_ hw
      simp only [edge_eq,hh]
      change _ + u j.succ ≤ _
      linarith only [he]
  filter_upwards [hB,w.eventually_step (sub_pos.mpr h)
    (a + B + u j.castSucc + δ j.succ - δ j.castSucc - γ i.succ + γ i.castSucc)]
    with T hm he
  intro d _ hz _
  refine Flight.forward hm (h₁ T) (le_trans ?_ hz)
  simp only [edge_eq,hh]
  change _ + u j.castSucc + B ≤ _
  linarith only [he]

#print axioms eventually_spread
end Ledger.Tilt
end ErdosWoods.Comparison.Orders.Cascade
