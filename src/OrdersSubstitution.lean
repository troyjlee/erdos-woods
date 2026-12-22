import OrdersSchedules
import SelectedPrimeCounts
import OAI.NumberTheory.Beal.PrimeEstimate.Main

/-!
# Independent neutral substitution over the quadratic columns

This specialization discharges the distribution estimates for all
four residue classes modulo twelve. The schedule is local algebra,
and the supply asserts actual readings in the thermal labs. No
short-row, convergence, distribution or selection hypothesis remains.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
variable {n : ℕ} {σ : Gal(K/ℚ)}
variable {S : Finset (FinPlace K)}
variable {F : FinPlace K → Flag K (Rows n)} {P₀ : Set (Pole K (Rows n))}
variable {J X : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X} {N : J → ℕ}
theorem distribution : Ledger.Distribution := fun a ha h' E _ hg =>
  denLog_mod_twelve a ha h' E hg

variable [IsGalois ℚ K]

theorem substitute (Y : Family K A (fun j => Rows (N j)))
    (P : WindowPrice.System K) (T : Test K A)
    (F : FinPlace K → ∀ j, Flag K (Rows (N j)))
    (P₀ : ∀ j, Set (Pole K (Rows (N j)))) (Δ : J → ℝ)
    (hk : 0 < κ) (ht : T.Pure) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hb : ∀ j, (P₀ j).Finite) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ v in cofinite, Y.Supply T hk P₀ δ v)
    (h : ∀ j σ, Schedule S (fun v => F v j) (P₀ j) σ (Δ j)) :
    (∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.direct 0) - (P.W v κ).cost (T + Y.localTest (F v)))) ≤
      P.C.cost (T + Y.direct Δ) - P.C.cost (T + Y.direct 0) + κ*T.fee := by
  have := Cone.costs
  have := bose
  have := profiles
  exact Y.compare P T F P₀ Δ PrimeEstimate.result distribution hk ht ht' hb hδ hs h

#print axioms distribution
#print axioms substitute
end ErdosWoods.Comparison.Orders.Discount
