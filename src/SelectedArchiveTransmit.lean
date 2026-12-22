import SelectedArchiveHand
import SelectedArchiveSupply

/-! # The current symbol delivers all of its selected characters -/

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


open Polar
omit [Nonempty m] in
theorem hand_over [IsGalois ℚ K] (h : Shows J ρ r A symbol)
    (hp : Pitch η) (hη : 2*s.height*η ≤ ε)
    {w' : ℝ} (hw : 0 ≤ w') (ht : 3^s.height*w' ≤ t)
    (N u : ℝ) (ℓ : ℕ) (a : slices p α × R)
    (ha : ∀ l x, J a.2 l x ≤ 1)
    (x₀ : Board K F₀) {o : ℕ} (ho : o ≤ ∑ l, J a.2 l x₀) (k₀ : m) :
    let W := D.batch p b V β A₀ x r
    let T := times V hh Z t N u
    ρ⁻¹ • (W.circuits a).out k₀ ∈ deliveries (W.prior T ℓ) I (exp (Z.cand p b))
      x₀.1⁻¹ (x₀.2.val.scale (exp (Z.cand p b)) (exp_pos _)) o w' := by
  let W := D.batch p b V β A₀ x r
  let T := times V hh Z t N u
  let d := D.past p b V β r
  have hs : lines W.rawSignal (W.marksAt T) dᶜ t ≤ W.terminal T t :=
    le_add_self.trans_eq (split_lines W.rawSignal (W.marksAt T) d t).symm

  exact Active.delivers_rotate (J a.2) _ (exp_pos _) hh ρ ha (W.uses a) hp hη hw ht
    (W.retain_background T ℓ a)
    ((D.exposed_one p b V β r hh Z J ρ t W.rawSignal h a).trans (hs.trans (W.retain_markers T ℓ)))
    x₀ ho k₀

#print axioms hand_over
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
