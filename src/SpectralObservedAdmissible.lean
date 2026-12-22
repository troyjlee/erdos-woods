import SpectralObservedLower
import SpectralObservedUpper
import SpectralAdmissibleTranslates

/-!
# Applying the admissible graph estimates to one programmed choice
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
    [IsGalois ℚ K]
    (P₁ : Placement V symbol G p r req lengths)
    (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
    (hp₀ : ∀ i, penalty (r' i) = 0) (hp₁ : ∀ i, penalty (r i) = 0)
    (hinj : Function.Injective (Sum.elim r' r))
    (hc : column M A (symbol ∘ r) (penalty ∘ r) = fun i => log (S i))
    (he : (finrank ℚ K:ℝ) * ∑ i, log (S i) = ∑ i, Metric.load req q₀ lengths i)
    (ha : ∀ i, a i ∈ Set.Icc 0 H)
    (fit : Admissible W S req q₀ D₀ a H θ G)

include P₁ blank hp₀ hp₁ hinj hc he ha fit in
theorem base_lower :
    forward (Opposite.logs W S) (Metric.load req q₀ lengths) a D'.width -
      costError (Polar.rate G * (H/2)) D'.fee D'.error (Opposite.extra θ a H K) ≤
      D'.observed r W a :=
  D'.forward_le r W a r' lengths req (fun b => (fit.available Y b).some)
    fit.positive fit.bounded fit.large fit.size fit.ordered ha fit.det hc
    P₁ blank hp₀ hp₁ hinj fit.basis fit.discr he

omit [Nonempty m] [Profiles] [IsGalois ℚ K] in
include hc fit in
theorem reduced_upper {a' : R → ℝ} (hr : ∀ i, a' i ∈ Set.Icc 0 H) (ho : Antitone a')
    (hj : Function.Injective r)
    (f : ι → Gal(K/ℚ) → R ≃ R)
    (assign : ∀ i l, ∃ d, Palette.multiplicity A (symbol ∘ r) i l = req d ∧
      f i l = q₀ d)
    (mass_eq : mass M (Direct.counts f A (symbol ∘ r)) = Metric.load req q₀ lengths) :
    D'.observed r W a' ≤
      forward (Opposite.logs W S) (Metric.load req q₀ lengths) a' D'.width + D'.error := by
  rw [← mass_eq]
  apply D'.pure_upper r W a' fit.positive fit.bounded fit.large ho hr fit.det hc
    fit.sshort hj fit.rows f
  intro i l
  obtain ⟨d,hd,hq⟩ := assign i l
  have hw := fit.witness D'.remote d
  rw [← hd,← hq] at hw
  exact hw

omit [Nonempty m] [Profiles] [IsGalois ℚ K] [Fintype L] in
include hc fit blank in
theorem flagged_upper {a' : R → ℝ} {W' : Matrix R R (𝓞 K)}
    (hr : ∀ i, a' i ∈ Set.Icc 0 H) (ho : Antitone a') (hm : W'.det = 1)
    (hM : Short W' (exp ((G:ℝ)^4))) (hj : Function.Injective (Sum.elim r r'))
    (L₀ : ℝ) (ht : |L₀| ≤ G) (h₁ : ∀ i, 1 ≤ S i) (hp : ∀ i, penalty (r' i) = L₀) :
    D'.observed (Sum.elim r r') (Mixed.extend W') (Mixed.depth a') ≤
      (∑ i, a' i * (D'.width + Opposite.logs W' S i)) + Mixed.error R K H L₀ + D'.error :=
  D'.mixed_upper r W' a' r' fit.bounded fit.large fit.size ho hr hm hc hM hj L₀ ht h₁ blank hp

#print axioms flagged_upper
#print axioms base_lower
#print axioms reduced_upper


end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
