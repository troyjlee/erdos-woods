import SpectralChoosePrice
import SpectralOppositeBudget

/-!
# Averaged forward estimate with the jet and residue credits canceled
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

namespace SelectedCost
open ErdosWoods.Comparison.Orders.Metric Tree.Polar

variable {R : Type} [Fintype R] [LinearOrder R]
    {G : ℕ} {x a z : R → α} {h S : R → ℝ} {v τ ε : ℝ}
    {W : Matrix R R (𝓞 K)}
    {L : Type} [Fintype L] {q : L → R → ℕ}
    {f : L → R ≃ R} {D : L → Matrix R R (𝓞 K)}
    {Q : R → ℕ}

variable (C : Fin (G^2) → SelectedCost M A P symbol penalty H (4*(G:ℝ)^5) v τ)
    (hs : ∀ i, 0 < S i) (hS : ∀ i, |log (S i)| ≤ G)
    (hg : 1 ≤ (G:ℝ)) (hi : Fintype.card (R ⊕ R) ≤ (G:ℝ))
    (hH : 0 ≤ H) (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)

open OAI.NumberTheory.Transcendence.Arith
variable {Y : Auxiliary.Pool R G} (e : ∀ c : Fin (G^2),
    Opposite W S q f D h H ε G (fun i => (Y.Q (c,i)).val))
  (w : L → ℝ) (j : ℕ) (σ : ℝ)

variable (ha : Function.Injective (Sum.elim a x))
    (hc : column M A (symbol ∘ Sum.elim a x) (penalty ∘ Sum.elim a x) =
      fun i => log (Paired.scales S i))
    (hb : ∀ i l j, multiplicity A (symbol ∘ a) i l j = 0)
    (h₀ : ∀ i, penalty (a i) = 0) (h₁ : ∀ i, penalty (x i) = 0)
include hs hS hg hi hH hh hr ha hc hb h₀ h₁

theorem Compared.forward_mean [Nonempty (Fin (G^2))] (hcomp : Compared C hh e w j σ x a)
    (hm : W.det = 1) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i r, q i r ≤ j)
    (hd : (NumberField.discr K).natAbs ≤ G)
    (he : (finrank ℚ K:ℝ) * ∑ i, log (S i) = ∑ i, Metric.load q f w i) :
    forward (Opposite.logs W S) (Metric.load q f w) h v -
      costError (rate G * (H/2)) σ τ (Opposite.extra ε h H K) ≤ 𝔼 c, (C c).value x W h := by
  refine Compared.average C hs hS hg hi hH hh hr e w j σ ha hc hb h₀ h₁ hcomp ?_
  intro c
  exact Opposite.budget Y c w (e c) hh hm hs hw hq hd he v

#print axioms Compared.forward_mean

end SelectedCost
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
