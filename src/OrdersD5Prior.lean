import SpectralBatchSetup
import OrdersD5Fixed
import OrdersLevelSelection

/-! # Prefix shortfall on every selected subalphabet -/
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

omit [Nonempty α] [Nonempty m] in
theorem batch_shortfall [Profiles] (ht : t ≤ N) (hu : 0 ≤ u)
    (hc : Calibrated β A₀ x hh Z G penalty t N u w E ℓ) :
    let Y := D.batch p b V β A₀ x r₀
    let T := times V hh Z t N u
    Y.capacity T + I.mass * Fintype.card (slices p α × R) * Fintype.card m *
      finrank ℚ K * T.prefixDepth * log ℓ +
      G.C.cost (Y.fixed T) - G.C.cost (Y.prior T ℓ) ≤
      I.mass * Fintype.card (slices p α × R) * Fintype.card m * E := by
  intro Y T
  let W : Matrix (slices p α × R) (slices p α × R) (𝓞 K) := 1
  have he := Y.initial_price T G ℓ W ht
  have hs := V.press_full β A₀ (fun i => x (insertAt p r₀ i)) (D.itinerary p b r₀)
    hh Z G t N u ℓ W W (one_mul _) 0
  change Y.press T ℓ G W (fun _ => 0) = _ at hs
  have hk := Finset.sum_le_sum (s:=univ) fun (i : slices p α × R) _ =>
    (abs_le.mp (hc (insertAt p r₀ i) (D.itinerary p b r₀ i) (appended_legal p b _) 0 le_rfl hu)).1
  simp only [zero_mul,add_zero,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hk
  rw [←hs,he] at hk
  rw [show T.prefixDepth = u from rfl]
  linarith only [hk]

#print axioms batch_shortfall
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
