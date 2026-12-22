import SelectedArchiveShare

/-! # A discount at the old markers by rotating the selected symbols -/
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

open Filtration
variable {m' : ℕ} (hm : 0 < m') (θ : ℝ)

def openPlaces :=
  (univ.filter (fun a : V.Index n c => V.position (p,.inl b) < V.position (V.event a))).biUnion
    (fun a => remote (Active.fence s F₀) (pastBand p b V hh Z a))

def Liquid : Prop :=
  ∀ a : V.Index n c, V.position (p,.inl b) < V.position (V.event a) →
    ∀ i : F₀.Piece, Rich (pastBand p b V hh Z a) hm θ (Active.interval (V.scheme.leaf a) i)


omit [Fintype R] in
theorem priced_cell (hθ : θ ≤ 1) (hp : Liquid p b V hh Z hm θ)
    (hj : ∀ i l x, J i l x ≤ 1)
    (i : slices p α × R) (a : V.Index n c) (ha : a ∈ D.pastCells p V β i.1) :
    (1 - θ) * ((V.scheme.band a).len *
      (boardMass F₀ (Function.curry (J i.2 (V.scheme.leaf a))) / s.share (V.scheme.leaf a))) ≤
    ∑ σ, ∑ v ∈ pool K (openPlaces p b V hh Z),
      v.place.weight * remoteCredit p b V hh Z J σ hm v i a := by
  have gap := D.earlier_gap p b V β i.1 ha
  have hT : remote (Active.fence s F₀) (pastBand p b V hh Z a) ⊆ openPlaces p b V hh Z :=
    fun _ he => mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,gap⟩,he⟩
  rw [mul_left_comm]
  refine le_trans ?_ (Active.target_price (J i.2) (V.scheme.leaf a)
    (pastBand p b V hh Z a) hm (V.scheme.label a) (hj _ _) (hp a gap) hT)
  refine mul_le_mul_of_nonneg_right (by rw [past_length]; linarith) ?_
  exact mul_nonneg (sub_nonneg.mpr hθ)
    (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) I.val.width_pos.le) (Active.scale_pos _).le)


theorem paid_history (hθ : θ ≤ 1) (hp : Liquid p b V hh Z hm θ)
    (hj : ∀ i l x, J i l x ≤ 1) :
    (1 - θ) * (Fintype.card Gal(K/ℚ) : ℝ) * (∑ i, D.hours p V β J i) ≤
    ∑ σ, ∑ v ∈ pool K (openPlaces p b V hh Z),
      v.place.weight * D.rebateAt p b V β hh Z J σ hm v := by
  rw [mul_assoc,mul_sum]
  simp only [D.hours_eq,rebateAt,mul_sum]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun a ha =>
    D.priced_cell p b V β hh Z J hm θ hθ hp hj i a ha) ?_
  apply le_of_eq
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]

#print axioms paid_history
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
