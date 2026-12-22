import SelectedArchiveDeposit

/-! # Reduced charge of the actual selected slate at each remote place -/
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

variable {m' : ℕ} (hm : 0 < m') {v : FinPlace K}
  (L : ScaledModel v (exp (Z.cand p b)))
  [IsGalois ℚ K] [Profiles] [L.WindowLaws] [NeZero ℓ]

theorem remote_price (h : Shows J ρ r A symbol)
    (hv : v.abv (discr K) = 1) {N u a : ℝ}
    (ht : Active.halfPower s * (log v.resPrime.val / v.resPrime.val) ≤ a*t)
    (hu : 0 ≤ a*u) :
    let W := D.batch p b V β A₀ x r
    let Y := times V hh Z t N u
    L.testPrice.cost ((W.prior Y ℓ).scale a) ≤
      a * W.total Y ℓ - I.mass * Fintype.card m * D.rebateAt p b V β hh Z J ρ hm v +
        L.testPrice.cost ((W.fixed Y).scale a) := by
  let W := D.batch p b V β A₀ x r
  let Y := times V hh Z t N u
  have h₀ : 0 ≤ a * t := le_trans (mul_nonneg (by unfold Active.halfPower; positivity)
    (div_nonneg (NeutralSubstitution.prime_log_pos _).le (NeutralSubstitution.prime_pos _).le)) ht
  have hc := D.receives p b V β r hh Z J ρ (a*t) hm v W.rawSignal h ht
  have hg := W.far_price Y (L:=L) a ℓ h₀ hu (exp_pos _) hv hc
  exact hg.trans_eq (by congr 3; exact D.sum_past p b V β r (remoteCredit p b V hh Z J ρ hm v))

#print axioms remote_price
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
