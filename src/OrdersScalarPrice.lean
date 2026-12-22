import OrdersScalarDirect

/-! # Both terminal and prefix deductions in a single local inequality -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {w₀ : Size} {F₀ : Discount.Layout w₀} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k F₀.Piece}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions F₀.mesh A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face F₀.mesh A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q F₀.mesh A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

open ErdosWoods.Comparison.Orders.Radicals
variable (J : R → s.Leaf → Board K F₀ → ℕ)
  (ρ : Gal(K/ℚ)) (t : ℝ)

variable {v : FinPlace K}
  (L : ScaledModel v (exp (Z.cand p b)))
  [IsGalois ℚ K] [Profiles] [L.WindowLaws] [NeZero ℓ]


open Jets
variable {Q : Prism v.resPrime K} {C : Finset ℝ} {Y : Haar.Division (Haar.base v.resPrime) C}


def nearCredit (v : FinPlace K) (Q : Prism v.resPrime K)
    (Y : Haar.Division (Haar.base v.resPrime) C) (ℓ : ℕ) :=
  ∑ i : slices p α × R, (Active.boardCredit (J i.2) Q Y + Active.frontCredit (J i.2) v ℓ)

omit [Nonempty m] in
theorem near_price (h : Shows J ρ r A symbol) (hu : ∀ i l x, J i l x ≤ 1)
    (sub : F₀.panelCuts v.resPrime ⊆ C) (ha : Available v Q)
    {N u a : ℝ} (hr : ∀ i, Active.Deep (J i) Q Y (a*t))
    (hf : ∀ i, Active.frontDeep (J i) Q Y ℓ (a*u))
    (hη : Pitch η) (hp : 2*s.height*η ≤ ε) (hd : 0 ≤ a*u) (ht : 3^s.height * (a*u) ≤ a*t) :
    let W := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    L.testPrice.cost ((W.prior T ℓ).scale a) ≤
      a * W.total T ℓ - I.mass * Fintype.card m * nearCredit (α:=α) p J v Q Y ℓ +
        L.testPrice.cost ((W.fixed T).scale a) := by
  have ht₀ : 0 ≤ a*t := (mul_nonneg (by positivity) hd).trans ht
  have h₁ := D.near_terminal p b V β A₀ x r hh Z J ρ (a*t) L h hu sub ha hr ht₀ N u t
  have h₂ := D.near_front p b V β A₀ x r hh Z J ρ t L h hu sub ha (N:=N) hf hη hp hd ht

  dsimp only
  rw [nearCredit,sum_add_distrib,mul_add]
  exact (D.batch p b V β A₀ x r).bill (times V hh Z t N u) (a:=a) h₁ h₂

#print axioms near_price
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
