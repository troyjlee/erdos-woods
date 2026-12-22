import SpectralJointSignals

/-!
# The cost identities for all single blocks of the chosen program
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)
    {ε : ℝ} (hh : 0 ≤ ε)
    {U g : ℝ} (Z : V.Display n c U g) (G : System K)
    {t N u : ℝ} {j : ℕ} {r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N)

omit [Nonempty α] [Nonempty m] [Profiles] [Fintype R] in
theorem batch_blank (blank : ∀ i j l, A j l (symbol (r i)) = ∅) (b' : Fin c) :
    D.batch p b V β A₀ x r = D.batch p b' V β A₀ x r := by
  have hr := D.itinerary_blank p b V β r blank b'
  have hs : V.sources β (fun i => x (insertAt p r i)) (D.itinerary p b r) =
      V.sources β (fun i => x (insertAt p r i)) (D.itinerary p b' r) := by
    funext i
    rw [sources,sources,hr]
  have hb : V.histories β (D.itinerary p b r) = V.histories β (D.itinerary p b' r) := by
    funext i
    rw [histories,histories,history,history,hr]
  unfold batch
  rw [hs,hb]

variable [DecidableEq R]
include ht

omit [Nonempty α] [Nonempty m] in
theorem outbound_change (hm : W.det ≠ 0) (ha : ∀ i, 0 ≤ a i) :
    let B₀ := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    let L := D.prime p B₀ T z ℓ
    D.changeAt p b V β A₀ x hh Z G r t N u z ℓ W a =
      G.C.cost (outbound (D.signal_typed p B₀.typed) W L (D.initial p z) a) - G.C.cost L := by
  intro B₀ T L
  rw [change_eq (ht:=ht),outbound_price (hm:=hm) (ha:=ha)]

omit [Nonempty α] [Nonempty m] in
theorem raised_change (y : ℝ) (hy : 0 ≤ y) :
    let B₀ := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    let L := D.prime p B₀ T z ℓ
    D.changeAt p b V β A₀ x hh Z G r t N u z ℓ 1 (fun _ => y) =
      G.C.cost (raised (D.signal_typed p B₀.typed) L (D.initial p z) y) - G.C.cost L := by
  intro B₀ T L
  rw [change_eq (ht:=ht),raised_price (hy:=hy)]

#print axioms batch_blank
#print axioms outbound_change
#print axioms raised_change

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
