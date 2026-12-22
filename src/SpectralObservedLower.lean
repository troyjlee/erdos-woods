import SpectralObserved

/-!
# Lower estimate for the actual observed packet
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


namespace Selection
variable {p β A₀ x hh Z Sys moduli C} (D' : Selection p β A₀ x hh Z Sys moduli C Y)

open OAI.NumberTheory.Beal.Width


variable [Nonempty (Fin (G^2))]
    (hs : ∀ i, 0 < S i) (hS : ∀ i, |log (S i)| ≤ G)
    (hg : 1 ≤ (G:ℝ)) (hi : Fintype.card (R ⊕ R) ≤ (G:ℝ))
    (ha : Antitone a) (hr : ∀ i, a i ∈ Set.Icc 0 H)
    (hm : W.det = 1)
    (hc : column M A (symbol ∘ r) (penalty ∘ r) = fun i => log (S i))


variable [IsGalois ℚ K] (P₁ : Placement V symbol G p r req lengths)
    (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
    (hp₀ : ∀ i, penalty (r' i) = 0) (hp₁ : ∀ i, penalty (r i) = 0)
    (hinj : Function.Injective (Sum.elim r' r))
    (hbasis : ∀ i, PivotBasis W (req i) (q₀ i) (D₀ i))
    (hd : (NumberField.discr K).natAbs ≤ G)
    (he : (finrank ℚ K:ℝ) * ∑ i, log (S i) = ∑ i, Metric.load req q₀ lengths i)

include hs hS hg hi ha hr hm hc P₁ blank hp₀ hp₁ hinj hbasis hd he

include D₁ in
theorem forward_le :
    forward (Opposite.logs W S) (Metric.load req q₀ lengths) a D'.width -
      costError (Polar.rate G * (H/2)) D'.fee D'.error (Opposite.extra θ a H K) ≤
      D'.observed r W a := by
  have bl : ∀ i l j, Palette.multiplicity A (symbol ∘ r') i l j = 0 := by
    intro i l j
    simp [Palette.multiplicity,markedLeaves,blank]
  have cp : column M A (symbol ∘ Sum.elim r' r) (penalty ∘ Sum.elim r' r) =
      fun i => log (Paired.scales S i) := by
    funext i
    cases i with
    | inl i =>
      change mass M (Palette.multiplicity A (symbol ∘ r')) i / finrank ℚ K - penalty (r' i) =
        log 1
      simp [mass,bl,hp₀]
    | inr i => exact congrFun hc i
  have hcomp := D'.compared r W a r' lengths req D₁ P₁ blank hp₀ ha hr
    (by rw [hm];exact one_ne_zero) (fun i => (hbasis i).regular)
  exact SelectedCost.Compared.forward_mean D'.cost hs hS hg hi D'.height ha hr D₁ lengths
    D'.j D'.fee hinj cp bl hp₀ hp₁ hcomp hm (fun i => (length_pos r lengths req P₁ i).le)
    (D'.req_le r lengths req P₁) hd he

#print axioms forward_le

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
