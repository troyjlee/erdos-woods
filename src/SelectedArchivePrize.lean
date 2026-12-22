import SelectedArchiveBase

/-! # The weighted sum of the near and far marker rebates -/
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

open Selected Jets

variable (S : Finset ℕ) {cuts : FinPlace K → Finset ℝ}
  (Q : (v : FinPlace K) → Prism v.resPrime K)
  (Y : (v : FinPlace K) → Haar.Division (Haar.base v.resPrime) (cuts v))
  {m' : ℕ} (hm : 0 < m') (G : ℕ)

open Filtration
variable [IsGalois ℚ K]

def prefixPart (ℓ : ℕ) :=
  ∑ i,
    ((∑ l, finitePair F₀ S Q Y (Function.curry (J i l)) / s.share l) +
      log ℓ * boardMass F₀ (Function.curry fun w => ∑ l, J i l w))

def award (ℓ : ℕ) :=
  ∑ v ∈ points K S ∪ distant p b V hh Z, v.place.weight * D.awardAt p b V β hh Z J ρ S Q Y hm ℓ v

theorem award_eq (hd : Disjoint (points K S) (distant p b V hh Z))
    (pr : ∀ p ∈ S, Nat.Prime p) [NeZero ℓ] (sub : ℓ.primeFactors ⊆ S) :
    D.award p b V β hh Z J ρ S Q Y hm ℓ =
      Fintype.card (slices p α) * prefixPart J S Q Y ℓ +
        ∑ v ∈ distant p b V hh Z, v.place.weight * D.rebateAt p b V β hh Z J ρ hm v := by
  rw [award,sum_union hd]
  apply congrArg₂ (·+·)
  · have hc := near_sum (α:=α) p J S Q Y ℓ
    rw [prefix_sum K pr (NeZero.ne ℓ) sub] at hc
    refine Eq.trans ?_ hc
    exact sum_congr rfl fun v hv => by rw [awardAt,ite_eq_left hv]
  · exact sum_congr rfl fun v hv => by rw [awardAt,ite_eq_right (disjoint_left.mp hd.symm hv)]

theorem award_sum (hd : Disjoint (points K S) (distant p b V hh Z))
    (pr : ∀ p ∈ S, Nat.Prime p) [NeZero ℓ] (sub : ℓ.primeFactors ⊆ S)
    {θ : ℝ} (hθ : θ ≤ 1) (hp : Liquid p b V hh Z hm θ)
    (hj : ∀ i l x, J i l x ≤ 1) :
    (Fintype.card Gal(K/ℚ):ℝ) *
      ((Fintype.card (slices p α):ℝ) * prefixPart J S Q Y ℓ +
        (1 - θ) * ∑ i, D.hours p V β J i) ≤
      ∑ σ : Gal(K/ℚ), D.award p b V β hh Z J σ S Q Y hm ℓ := by
  simp_rw [fun σ => D.award_eq p b V β hh Z J σ S Q Y hm hd pr sub]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,mul_left_comm _ (1-θ),←mul_assoc (1-θ)]
  exact add_le_add (le_refl _) (D.paid_history p b V β hh Z J hm θ hθ hp hj)

#print axioms award_sum
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
