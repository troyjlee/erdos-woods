import SelectedPrimePowers
import PrimeNumberTheoremAnd.Wiener

/-!
# The logarithmic density of each reduced residue class modulo twelve

The arithmetic input is the pinned `WeakPNT_AP`. The two unrelated
bounded-variation lemmas in the same upstream file are not dependencies.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

theorem denLog_mod_twelve (a : ℕ) (ha : a.Coprime 12) (ha' : a < 12)
    (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => (∑ p ∈ (denominators I (logBand hg t)).filter
      (fun p => p.val % 12 = a), log p.val) / exp t) atTop
      (𝓝 ((1 / I.lo - exp g / I.hi) / 4)) := by
  refine denLog_mod_twelve_of_mangoldt a ?_ I hg hg'
  have h := WeakPNT_AP (by decide) ha ha'
  rw [show Nat.totient 12 = 4 by decide, Nat.cast_ofNat] at h
  exact h

end ErdosWoods.Comparison.Orders.Discount
