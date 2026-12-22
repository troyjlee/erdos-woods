import OrdersD5Mean

/-! # Average extension price of a restricted experiment -/
set_option autoImplicit false
set_option maxHeartbeats 900000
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
    {t N u : ℝ} {j : ℕ} {lower r E : ℝ}
variable [Nonempty α]
    {J : Type} [Fintype J] [Nonempty J]
    (moduli : J → ℕ) {A₁ ρ : ℝ}
    (hb : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H)

variable {R : Type} [Fintype R] (r₀ : R → α)

variable [DecidableEq R] {ξ : ℕ}

variable {L₀ Δ : ℕ} {S δ₀ : ℝ} (D₀ : Config V symbol penalty H B n c)
    (f : ℕ → ℕ) [Profiles]

include hb hH in
theorem extension_mean (hr : Function.Injective r₀) (ht : t ≤ N)
    (hz : 0 ≤ z) (hu : z+n*H ≤ u)
    (hξ : 0 < ξ) (hf : ∀ i, 0 < f i) (hstep : ∀ i, f (i+Δ) = f i * ξ)
    (htight : Tight β A₀ x hh Z G (fun i : Fin (L₀+Δ) => f i) symbol penalty H B
      t N u w S)
    (herr : (Fintype.card α:ℝ) * (2*S*Δ/L₀) ≤ δ₀) :
    let Y := D₀.batch p b V β A₀ x r₀
    let T := times V hh Z t N u
    let W := D₀.runMatrix p (1 : Matrix R R (𝓞 K))
    let u' := D₀.runDepth p z (0 : R → ℝ)
    (𝔼 i : Fin L₀,
       (I.mass * Fintype.card (slices p α × R) * Fintype.card m * finrank ℚ K *
         (T.prefixDepth - 𝔼 a, D₀.initial p z a) * log ξ -
         (G.C.cost (Y.assayAt T (f i * ξ) W u') - G.C.cost (Y.assayAt T (f i) W u')))) ≤
      δ₀ * I.mass * Fintype.card (slices p α) * Fintype.card m := by
  intro Y T W u'
  have he := D₀.friction_mean p b V β A₀ x hh Z G hb hH r₀ f hr ht hz hu hξ hf hstep htight
  refine le_trans (le_trans ?_ he) ?_
  · apply expect_le_expect
    intro i _
    rw [friction,observed_eq,observed_eq,PacketBatch.press_eq _ _ _ _ _ _ ht,
      PacketBatch.press_eq _ _ _ _ _ _ ht,lengthRate]
    dsimp only [Y,T,W,u',times]
    ring_nf
    exact le_rfl
  · rw [←Fintype.card_congr (chart p α),Fintype.card_prod,Nat.cast_mul]
    have := I.mass_pos
    linarith only [mul_le_mul_of_nonneg_right herr
      (by positivity : 0 ≤ Fintype.card m * I.mass * Fintype.card (slices p α))]

#print axioms extension_mean
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
