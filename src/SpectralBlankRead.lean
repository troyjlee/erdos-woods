import SpectralBlankPath

/-!
# Replace the chosen index on a block of blank letters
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

variable (blank : ∀ i j l, A j l (symbol (r i)) = ∅)
include blank

omit [Nonempty α] [Fintype R] in
theorem itinerary_blank (b' : Fin c) (i : slices p α × R) :
    V.path β (D.itinerary p b r i) = V.path β (D.itinerary p b' r i) := by
  apply V.path_blank
  intro j l
  simp only [insertAt,fiber,Tensor.peel_here,blank]

omit [Nonempty α] [Nonempty m] in
theorem observed_blank (b' : Fin c) (t N u z : ℝ) (ℓ : ℕ) :
    D.observed p b V β A₀ x hh Z G r t N u z ℓ W a =
      D.observed p b' V β A₀ x hh Z G r t N u z ℓ W a := by
  exact V.press_path β A₀ _ _ hh Z G t N u ℓ _ (D.itinerary_blank p b V β r blank b') _ _

#print axioms observed_blank

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
