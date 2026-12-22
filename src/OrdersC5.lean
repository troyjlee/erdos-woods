import OrdersAllStages

/-! # Uniform sweep and simultaneous level selection for every calibrated family -/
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
variable {V} [IsGalois ℚ K] [Profiles]
    {e : Type} [Fintype e] {Aux : e → Type}
    [∀ a, Finite (Aux a)] [∀ a, AddCommGroup (Aux a)]
    {red : ∀ a, 𝓞 K →+ Aux a}
variable {r' : ℝ}

theorem level {a b : ℝ}
    (hn : 0 < n) (hc : 0 < c)
    (hmesh : V.Clear U) (h₀ : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (lower : J → ℝ) (hℓ : ∀ i, 0 < moduli i)
    (rdy : ∀ i, ReadyAt (V.clock.site none) red (moduli i) j (lower i))
    (hp : ∀ i, ∃ l, moduli i ∣ q^l)
    (hB : 0 ≤ B) (h₁ : 0 ≤ w) (hr : 0 ≤ r)
    (hπ : ∀ i, 0 ≤ penalty i ∧ penalty i ≤ B)
    (hsp : ∀ i, n * B + log (moduli i) + max (lower i) 0 ≤ w)
    (hx : Startup (c:=c) β A₀ x V penalty w r)
    (ha : 0 < a) (hs : a*H ≤ 1) (hl : 0 ≤ b)
    (hz : 0 ≤ z) (hz' : z+n*H ≤ u)
    (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hN : t ≤ N) (hρ : 0 < ρ)
    (hsmall : SmallSteps (c:=c) V β A₀ x N r')
    (hf : ∀ᶠ g : ℝ in atTop, ∀ (Z : V.Display n c U g) (G : System K),
      ∀ i, Calibrated β A₀ x hh Z G penalty t N u w E (moduli i)) :
    let S := Tensor.spread n H a b (limitRate K w B n) (startupLoss K r) E
    ∀ᶠ g : ℝ in atTop, ∀ (Z : V.Display n c U g) (G : System K),
      Tight β A₀ x hh Z G moduli symbol penalty H B t N u w S ∧
      ∃ (p : Fin n) (D : Config V symbol penalty H B n c),
      D.Wins p V β A₀ x hh Z G moduli hb hH t N u w z
        (2*S/n + (r'+ρ)/(Fintype.card m*I.mass)) := by
  intro S
  filter_upwards [hf,baseline_eventually V β A₀ x hh hd hw hu ht hN hρ hsmall w z hb hH hz']
    with g hg hbase
  intro Z G
  have hT := tight (symbol:=symbol) β A₀ x hh Z G moduli hN hmesh h₀ hpad hu ht hd hj hm lower
    hℓ rdy hB h₁ hr hπ hsp hx (hg Z G) ha hs hl hH
  refine ⟨hT,chosen V β A₀ x hh Z G moduli hb hH hn hc hp (hbase Z G) ?_⟩
  exact fun h D i => (hT D h i).1 z hz hz'

#print axioms level
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
