import OrdersD5Range
import OrdersD5Prior

/-! # The range bound from the method's integral-basis estimate -/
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
theorem batch_range {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ i : Fin n → α, ∀ v : Track n c k, v.legal →
      A₀.length (Tree.Source.run (V.path β v) (x i)) ≤ L)
    (j : m) (i : slices p α × R) :
    log (Set.range fun z => (D.batch p b V β A₀ x r₀).waves j z i).ncard ≤
      Fintype.card d * (L+2) := by
  apply PacketBatch.range_log β _ hl
  intro z a
  erw [PacketBatch.waves,Output.waves,PacketBatch.circuits,
    Implementation.combined,Circuit.out_pull]
  let Y := D.batch p b V β A₀ x r₀
  refine le_trans ((A₀.spec (Y.src i)).prep.short (z.1 i,z.2 i) j a) (exp_le_exp.mpr ?_)
  exact he (insertAt p r₀ i) (D.itinerary p b r₀ i) (appended_legal p b _)

#print axioms batch_range
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
