import OrdersSubstitution

/-!
# Neutral substitution with an independent allowance for the initial list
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
variable [IsGalois ℚ K]

theorem substitute_allowance {cT : ℝ} (Y : Family K A (fun j => Rows (N j)))
    (P : WindowPrice.System K) (T : Test K A)
    (F : FinPlace K → ∀ j, Flag K (Rows (N j)))
    (P₀ : ∀ j, Set (Pole K (Rows (N j)))) (Δ : J → ℝ)
    (hk : 0 < κ) (ht : T.Pure) (ha : Allowance P κ T cT) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hb : ∀ j, (P₀ j).Finite) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ v in cofinite, Y.Supply T hk P₀ δ v)
    (h : ∀ j σ, Schedule S (fun v => F v j) (P₀ j) σ (Δ j)) :
    (∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.direct 0) - (P.W v κ).cost (T + Y.localTest (F v)))) ≤
      P.C.cost (T + Y.direct Δ) - P.C.cost (T + Y.direct 0) + cT := by
  have := Cone.costs
  have := bose
  have := profiles
  refine Y.limit_allowance hk P T S F P₀ δ ht ha ht' hδ.le Δ ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with a h₁ h₂
  have hd : ∀ j, 0 ≤ a * Δ j := fun j => mul_nonneg (show 0 < a from h₂).le (h j 1).pos
  exact ⟨hd,Y.select hd hk T S F P₀ δ PrimeEstimate.result hb hδ hs
    (Family.syndetic distribution h h₁)⟩

#print axioms substitute_allowance
end ErdosWoods.Comparison.Orders.Discount
