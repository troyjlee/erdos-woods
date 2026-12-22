import SpectralSelection

/-!
# Comparison for any placement of the current packet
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

variable {n G h : ℕ} {a : Fin n} {pick : Fin n → Fin (G^2)}
    {row : Fin n → α} {d : Fin (G^2)}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n (G^2))
    (h : ℕ) (p : Fin n) (b : Fin (G^2)) (F : Face M A P symbol penalty H B)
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
    {U g : ℝ} (Z : V.Display n (G^2) U g) (Sys : System K)
    {t N u : ℝ} {j : ℕ} {E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R L : Type} [Fintype R] [Fintype L]
  (r : R → α) (W : Matrix R R (𝓞 K)) (a : R → ℝ)

open Polar

open ErdosWoods.Comparison.Orders.Metric
variable (r' : R → α) (z : ℝ) (ℓ : ℕ) [Profiles]
  (ht : t ≤ N) [LinearOrder R]
variable {Y : Auxiliary.Pool R G}
    (place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ)))
    (hmesh : V.Clear U) (lengths : L → ℝ)
    (req : L → R → ℕ) {q₀ : L → R ≃ R} {D₀ : L → Matrix R R (𝓞 K)}
    {S : R → ℝ} {θ : ℝ}
    (D₁ : ∀ b : Fin (G^2), Opposite W S req q₀ D₀ a H θ G (fun i => (Y.Q (b,i)).val))

variable {V} (C : Config V symbol penalty H B n (G^2))


structure Placement (V : Palette q M A δ) (symbol : α → Fin (k+1)) (G : ℕ) (p : Fin n)
    (r : R → α) (req : L → R → ℕ) (lengths : L → ℝ) where
  address : L → ι
  place : (Fin (G^2) × L) ↪ (V.Spot n (G^2) × Gal(K/ℚ))
  spot : ∀ b l, (place (b,l)).1 = (p,Sum.inl (b,address l))
  length : ∀ b l, (V.pieceAt (place (b,l)).1).len = lengths l
  orders : ∀ b l i, req l i = Palette.multiplicity A (symbol ∘ r) (address l) (place (b,l)).2 i

namespace Selection
variable {p β A₀ x hh Z Sys moduli C} (D' : Selection p β A₀ x hh Z Sys moduli C Y)

variable [Nonempty (Fin (G^2))] [IsGalois ℚ K]
  (P₁ : Placement V symbol G p r req lengths)
  (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
  (hp₀ : ∀ i, penalty (r' i) = 0)
  (ha : Antitone a) (hr : ∀ i, a i ∈ Set.Icc 0 H)
  (hM : W.det ≠ 0) (hD : ∀ i, (D₀ i).det ≠ 0)
include P₁ blank hp₀ hr hM hD

theorem compared :
    SelectedCost.Compared D'.cost ha D₁ lengths D'.j D'.fee r r' := by
  obtain ⟨T⟩ := C.auxiliary_basis p r' D'.z hp₀
  have hz := D'.radius_pos.le.trans D'.starts
  have hu : D'.z+n*H ≤ D'.u := by
    linarith only [D'.depth,D'.height,D'.radius_pos]
  refine C.compared_mean p β A₀ x hh Z Sys moduli D'.columns D'.height r W a r' D'.z lengths
    req D₁ D'.tight D'.wins D'.spread_nonneg D'.reaches D'.radius_pos D'.starts D'.depth
    D'.log_bound ha ?_
  intro i
  have : NeZero (moduli i) := ⟨(D'.nonzero i).ne'⟩
  exact C.settled_at p V β A₀ x hh Z Sys D'.height r W a r' D'.z (moduli i) D'.ordered
    P₁.place D'.mesh lengths req D₁ D'.small D'.padded hz hu D'.delay D'.precision
    D'.margin_nonneg D'.startup D'.penalty_le (D'.clearance i) D'.positive D'.enough
    D'.remote (D'.ready i) blank P₁.address P₁.spot P₁.length T hp₀ P₁.orders ha hr hM hD

#print axioms compared

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
