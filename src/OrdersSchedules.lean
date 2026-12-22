import OrdersRowStep
import OrdersNeutralRows

/-!
# The independent-orders row theorem for an arbitrary finite family

The admissibility condition uses just integral monomial rows, label
matching, and the strict flag inequality. Both the choice of prime
and the simultaneous degree-dependent clearance are conclusions.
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

inductive Schedule (S : Finset (FinPlace K)) (F : FinPlace K → Flag K (Rows n))
    (P₀ : Set (Pole K (Rows n))) (σ : Gal(K/ℚ)) : ℝ → Prop
| mk {ι : Type} [Fintype ι] (U : Program K ι) (b : ι → ℕ)
    (hS : U.S = S) (h : U.Compatible b n F P₀ σ) (hr : U.Rich n) :
    Schedule S F P₀ σ (U.gain b n)

namespace Schedule

theorem pos {d : ℝ} (h : Schedule S F P₀ σ d) : 0 ≤ d := by
  cases h with
  | mk U b _ _ _ =>
    exact add_nonneg (U.ledger.nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (U.ledger.nonneg _) zero_le_two))

theorem often {d : ℝ} (h : Schedule S F P₀ σ d)
    (hp : Ledger.Distribution) {a : ℝ} (ha : a < 1) :
    Program.Often S F P₀ (a*d) σ := by
  cases h with
  | mk U b eq hc hr => rw [←eq]; exact hc.often hp hr ha

end Schedule

namespace Family

theorem syndetic {F : FinPlace K → ∀ j, Flag K (Rows (N j))}
    {P₀ : ∀ j, Set (Pole K (Rows (N j)))} {Δ : J → ℝ} (hp : Ledger.Distribution)
    (h : ∀ j σ, Schedule S (fun v => F v j) (P₀ j) σ (Δ j)) {a : ℝ} (ha : a < 1) :
    Syndetic S F P₀ (fun j => a*Δ j) := by
  have hh := eventually_all.mpr fun j => eventually_all.mpr fun σ => (h j σ).often hp ha
  obtain ⟨g,hg,hg'⟩ := ((show ∀ᶠ g in 𝓝[>] (0:ℝ), 0 < g from self_mem_nhdsWithin).and hh).exists
  exact ⟨g,hg,fun j σ => hg' j σ hg⟩

variable [IsGalois ℚ K]

theorem compare [Profiles] (Y : Family K A (fun j => Rows (N j)))
    (P : WindowPrice.System K) (T : Test K A)
    (F : FinPlace K → ∀ j, Flag K (Rows (N j)))
    (P₀ : ∀ j, Set (Pole K (Rows (N j)))) (Δ : J → ℝ)
    (hpnt : PrimeEstimate.Result) (hp : Ledger.Distribution)
    (hk : 0 < κ) (ht : T.Pure) (ht' : ∀ j, 0 ≤ Y.depth j)
    (hb : ∀ j, (P₀ j).Finite) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ v in cofinite, Y.Supply T hk P₀ δ v)
    (h : ∀ j σ, Schedule S (fun v => F v j) (P₀ j) σ (Δ j)) :
    (∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.direct 0) - (P.W v κ).cost (T + Y.localTest (F v)))) ≤
      P.C.cost (T + Y.direct Δ) - P.C.cost (T + Y.direct 0) + κ*T.fee := by
  refine Y.neutral hk P T S F P₀ δ hpnt ht ht' Δ (fun j => (h j 1).pos) hb hδ hs ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact syndetic hp h ha

end Family
#print axioms Family.compare
end ErdosWoods.Comparison.Orders.Discount
