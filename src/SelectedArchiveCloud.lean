import SelectedArchiveMarket

/-! # A common mesh and tail threshold for all candidates and all earlier cells -/
set_option autoImplicit false
set_option maxHeartbeats 800000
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

open NeutralSubstitution
def envelope (a : V.Index n c) :=
  Circuit.markerBand (V.scheme.band a) (V.scheme.leaf a) hh

lemma past_shape (a : V.Index n c) :
    (pastBand p b V hh Z a).len = (envelope V hh a).len ∧
    (pastBand p b V hh Z a).lo =
      exp (Z.timeAt a - Z.cand p b) * (envelope V hh a).lo := by
  refine ⟨by rw [past_length,envelope,Circuit.marker_len],?_⟩
  simp only [pastBand,Cells.physical,Circuit.markerBand,envelope,pad,Band.scale,exp_sub,exp_neg]
  ring

def Clearance (M : ℝ) := ∀ p : Fin n, ∀ b : Fin c, ∀ a : V.Index n c,
  V.position (p,.inl b) < V.position (V.event a) → M ≤ (pastBand p b V hh Z a).lo

theorem clear_eventually (M : ℝ) :
    ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g, Clearance V hh Z M := by
  have good : ∀ᶠ g : ℝ in atTop, ∀ a : V.Index n c,
      M / (envelope V hh a).lo ≤ exp g :=
    eventually_all.mpr fun a => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [good] with g hg Z p b a ha
  rw [(past_shape p b V hh Z a).2,←div_le_iff₀ (envelope V hh a).pos]
  refine (hg a).trans (exp_le_exp.mpr ?_)
  exact le_sub_iff_add_le'.mpr (Z.monotone ha)

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
