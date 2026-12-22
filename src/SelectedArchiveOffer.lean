import SelectedArchiveCloud

/-! # Availability of the discounted cover, with a bound for its aggregate depth -/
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

def issueSize {n c : ℕ} (V : Palette q F₀.mesh A δ) (ε : ℝ) :=
  ∑ a : V.Index n c, ((V.scheme.band a).len + 2*ε + 1)

theorem remote_total [IsGalois ℚ K] {C M : ℝ} (hc : 0 ≤ C)
    (h : ∀ D : Band, M ≤ D.lo →
      (∑ p ∈ remote (Active.fence s F₀) D, log p.val / p.val) ≤ (D.len+1)*C)
    (hl : Clearance V hh Z M) :
    (∑ v ∈ pool K (openPlaces p b V hh Z),
      v.place.weight * (log v.resPrime.val / v.resPrime.val)) ≤ issueSize (n:=n) (c:=c) V ε * C := by
  rw [pool_sum (K:=K) _ (fun p => log p.val / p.val),issueSize,sum_mul]
  refine (cost_union _ _ _ (fun p => (div_pos (prime_log_pos p) (prime_pos p)).le)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun a _ => ?_
  split_ifs with ha
  · exact (h _ (hl p b a ha)).trans_eq (by rw [past_length])
  · exact mul_nonneg (by linarith [(V.scheme.band a).len_pos]) hc


structure Available (L C θ : ℝ) {m' : ℕ} (hm : 0 < m') : Prop where
  market : Liquid p b V hh Z hm θ
  large : ∀ v ∈ pool K (openPlaces p b V hh Z), L ≤ (v.resPrime.val:ℝ)
  total : (∑ v ∈ pool K (openPlaces p b V hh Z),
    v.place.weight * (log v.resPrime.val / v.resPrime.val)) ≤ issueSize (n:=n) (c:=c) V ε * C

theorem liquid_late [IsGalois ℚ K] (hp : PrimeEstimate.Result) {θ L C M : ℝ} (hθ : 0 < θ)
    (hc : 0 ≤ C)
    (h : ∀ D : Band, M ≤ D.lo →
      (∑ p ∈ remote (Active.fence s F₀) D, log p.val / p.val) ≤ (D.len+1)*C) :
    ∃ m' : ℕ, ∃ hm : 0 < m', ∀ᶠ g : ℝ in atTop, ∀ Z : V.Display n c U g,
      ∀ p b, Available p b V hh Z L C θ hm := by
  obtain ⟨m',hm,A₁,h₁⟩ := rich_family hp
    (fun x : s.Leaf × F₀.Piece => Active.interval x.1 x.2) (envelope (n:=n) (c:=c) V hh) hθ
  obtain ⟨A₂,h₂⟩ := remote_large (Active.fence s F₀) L
  refine ⟨m',hm,?_⟩
  filter_upwards [clear_eventually (n:=n) (c:=c) (U:=U) V hh A₁,
    clear_eventually (n:=n) (c:=c) (U:=U) V hh A₂,
    clear_eventually (n:=n) (c:=c) (U:=U) V hh M] with g h₁' h₂' h₃' Z p b
  refine ⟨fun a ha i => h₁ a _ (past_shape p b V hh Z a).1 (h₁' Z p b a ha)
    (V.scheme.leaf a,i),?_,remote_total p b V hh Z hc h (h₃' Z)⟩
  intro v hv
  obtain ⟨p',hp',hpm⟩ := mem_biUnion.mp hv
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hp'
  rw [mem_pPlaces.mp hpm]
  exact h₂ _ (h₂' Z p b a (mem_filter.mp ha).2) p' he

#print axioms liquid_late
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
