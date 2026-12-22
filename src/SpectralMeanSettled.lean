import SpectralSettledAt
import SpectralRestrictBound
import SpectralChoosePrice

/-!
# The mean over prefix moduli realizes the joint face comparison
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


variable {V} (htight : Tight β A₀ x hh Z Sys moduli symbol penalty H B t N u w A₁)
    (C : Config V symbol penalty H B n (G^2))
    (hwin : C.Wins p V β A₀ x hh Z Sys moduli hb hH t N u w z E)
    (hA : 0 ≤ A₁) (ha' : H ≤ ρ) (hρ : 0 < ρ) (hz' : ρ ≤ z)
    (hu' : z+H+ρ+n*H ≤ u) (hB : 4*(G:ℝ)^5 ≤ B)

def comparisonCost : Fin (G^2) → SelectedCost M A (V.clock.site none).resPrime symbol penalty H
    (4*(G:ℝ)^5) (meanResidual K penalty n w moduli) (tolerance α H E A₁ ρ) :=
  fun b => (C.selected p b β A₀ x hh Z Sys moduli hb hH htight hwin hA ha' hρ hz' hu').restrictBound hB

variable [Nonempty (Fin (G^2))] (ha : Antitone a) {σ : ℝ}
omit [Nonempty m] [Profiles] in
theorem compared_mean (hyp : ∀ i, C.Settled p V β A₀ x hh Z Sys r W a r' z (moduli i)
      lengths req D₁ ha (residual K penalty n w (moduli i)) σ t N u (j:=j)) :
    SelectedCost.Compared (C.comparisonCost p β A₀ x hh Z Sys moduli hb hH z htight hwin hA ha' hρ hz' hu' hB)
      ha D₁ lengths j σ r r' := by
  unfold SelectedCost.Compared
  simp only [comparisonCost,SelectedCost.restrictBound,selected,meanRead,meanResidual]
  apply Balanced.mean
  exact hyp

#print axioms compared_mean

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
