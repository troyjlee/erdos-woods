import OrdersSelect

/-! # Uniform comparisons for all stages, candidates, powers and bounded shifts -/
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

/-- The shifts vary without changing any operator or predecessor choice. -/
def Tight (symbol : α → Fin (k+1)) (penalty : α → ℝ) (H B t N u w S : ℝ) : Prop :=
  ∀ (D : Config V symbol penalty H B n c) (h : ℕ) (i : J),
    (∀ z, 0 ≤ z → z+n*H ≤ u →
      |D.deviation h β A₀ x hh Z G t N u w z (moduli i)| ≤ S) ∧
    ∀ z z' ρ, 0 < ρ → ρ ≤ z → z+ρ+n*H ≤ u → |z'-z| ≤ ρ →
      D.deviation h β A₀ x hh Z G t N u w z' (moduli i) -
      D.deviation h β A₀ x hh Z G t N u w z (moduli i) ≤ 2*S*|z'-z|/ρ

omit [Fintype J] [Nonempty J] in
theorem tight {a b : ℝ}
    (ht' : t ≤ N) (hmesh : V.Clear U)
    (h₀ : Pitch η) (hpad : 2*s.height*η ≤ ε)
    (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t) (hd : 0 ≤ δ)
    (hj : 1 ≤ j) (hm : Fintype.card s.Leaf ≤ j)
    (lower : J → ℝ) (hℓ : ∀ i, 0 < moduli i)
    (rdy : ∀ i, ReadyAt (V.clock.site none) red (moduli i) j (lower i))
    (hB : 0 ≤ B) (h₁ : 0 ≤ w) (hr : 0 ≤ r)
    (hπ : ∀ i, 0 ≤ penalty i ∧ penalty i ≤ B)
    (hsp : ∀ i, n * B + log (moduli i) + max (lower i) 0 ≤ w)
    (hx : Startup (c:=c) β A₀ x V penalty w r)
    (hf : ∀ i, Calibrated β A₀ x hh Z G penalty t N u w E (moduli i))
    (ha : 0 < a) (hs : a*H ≤ 1) (hb : 0 ≤ b) (hH : 0 ≤ H) :
    Tight β A₀ x hh Z G moduli symbol penalty H B t N u w
      (Tensor.spread n H a b (limitRate K w B n) (startupLoss K r) E) := by
  intro D h i
  let _ : NeZero (moduli i) := ⟨(hℓ i).ne'⟩
  have hacc := accurate β A₀ x hh Z G D h ht' hmesh h₀ hpad hu ht hd hj hm
    (rdy i) hB h₁ hr hπ (hsp i) hx (hf i)
  have hf := D.mixtures h β A₀ x hh Z G t N u (moduli i)
  constructor
  · intro z hz hz'
    simpa only [Fintype.card_fin,deviation,depth] using Tensor.discrepancy_bound hacc
      (D.legal h hH) (D.prior h) hz (by simpa only [Fintype.card_fin] using hz') ha hs hb
  · intro z z' ρ hρ hl hu' hd'
    simpa only [Fintype.card_fin,deviation,depth] using Tensor.discrepancy_secant hacc hf
      (D.legal h hH) (D.prior h) ha hs hb hρ hl
      (by simpa only [Fintype.card_fin] using hu') hd'

#print axioms tight
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
