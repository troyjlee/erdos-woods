import SpectralObserved

/-!
# Upper estimates for the observed pure and mixed readings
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

variable (hM : Short W (exp ((G:ℝ)^4)))

include hS hg ha hr hm hM hc
omit [Nonempty m] [Profiles]
include hs in
theorem pure_upper (hinj : Function.Injective r)
    (hl : Fintype.card R ≤ (G:ℝ))
    (f : ι → Gal(K/ℚ) → R ≃ R)
    (hw : ∀ i l, Tensor.Witness (V.clock.site none).resPrime W Metric.earlier
      (Palette.multiplicity A (symbol ∘ r) i l) (Direct.counts f A (symbol ∘ r) i l)) :
    D'.observed r W a ≤ forward (Opposite.logs W S) (mass M (Direct.counts f A (symbol ∘ r)))
      a D'.width + D'.error := by
  apply expect_le univ_nonempty
  intro b _
  exact (D'.cost b).pure_le hs hS hg ha hr hm hM hinj hl hc f hw

include hi in
theorem mixed_upper (hinj : Function.Injective (Sum.elim r r'))
    (L₀ : ℝ) (ht : |L₀| ≤ G) (h₁ : ∀ i, 1 ≤ S i)
    (blank : ∀ i j l, A j l (symbol (r' i)) = ∅)
    (hp : ∀ i, penalty (r' i) = L₀) :
    D'.observed (Sum.elim r r') (Mixed.extend W) (Mixed.depth a) ≤
      (∑ i, a i * (D'.width + Opposite.logs W S i)) + Mixed.error R K H L₀ + D'.error := by
  have bl : ∀ i l j, Palette.multiplicity A (symbol ∘ r') i l j = 0 := by
    intro i l j
    simp [Palette.multiplicity,markedLeaves,blank]
  have cp : column M A (symbol ∘ Sum.elim r r') (penalty ∘ Sum.elim r r') =
      fun i => log (Mixed.scales S L₀ i) := by
    funext i
    cases i with
    | inl i => exact congrFun hc i
    | inr i =>
      change mass M (Palette.multiplicity A (symbol ∘ r')) i / finrank ℚ K - penalty (r' i) =
        log (exp (-L₀))
      simp [mass,bl,hp]
  apply expect_le univ_nonempty
  intro b _
  exact (D'.cost b).mixed_le hS hg hi D'.height ha hr hm hM hinj L₀ ht h₁ cp bl

#print axioms pure_upper
#print axioms mixed_upper

end Selection

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
