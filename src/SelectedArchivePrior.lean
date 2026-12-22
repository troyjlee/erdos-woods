import SelectedArchiveCharged
import SelectedArchiveCount
import OrdersScalarSum
import OrdersPriorRemote

/-! # Joint price of the archived signals at all participating places -/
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

def awardAt [IsGalois ℚ K] (ℓ : ℕ) (v : FinPlace K) :=
  if v ∈ points K S then nearCredit (α:=α) p J v (Q v) (Y v) ℓ
  else D.rebateAt p b V β hh Z J ρ hm v

def deep [IsGalois ℚ K] : Prop :=
  ∀ v ∈ points K S, ∀ i,
    Active.Deep (J i) (Q v) (Y v) ((G:ℝ)^110) ∧
    ∀ ℓ : ℕ, [NeZero ℓ] → Real.log ℓ ≤ (G:ℝ)^45 →
      Active.frontDeep (J i) (Q v) (Y v) ℓ ((G:ℝ)^60)

omit [Fintype R] in
theorem prepare_one [IsGalois ℚ K] (i : R) (v : FinPlace K) :
    ∀ᶠ G : ℕ in atTop,
    Active.Deep (J i) (Q v) (Y v) ((G:ℝ)^110) ∧
    ∀ ℓ : ℕ, [NeZero ℓ] → Real.log ℓ ≤ (G:ℝ)^45 →
      Active.frontDeep (J i) (Q v) (Y v) ℓ ((G:ℝ)^60) := by
  filter_upwards [Active.depths (J i) (Q v) (Y v),eventually_ge_atTop 1] with G h hg
  have hG : (1:ℝ) ≤ G := by exact_mod_cast hg
  exact ⟨h.1 _ (pow_le_pow_right₀ hG (by decide)),
    fun ℓ _ he => h.2 _ le_rfl ℓ (he.trans (pow_le_pow_right₀ hG (by decide)))⟩

theorem deep_eventually [IsGalois ℚ K] : ∀ᶠ G in atTop, deep J S Q Y G :=
  (points K S).eventually_all.mpr fun v _ =>
    eventually_all.mpr fun i => prepare_one J Q Y i v

def distant := Archive.pool K (openPlaces p b V hh Z)

def priorScale := Tuning.priorDepth s (points K S) (distant p b V hh Z) G

theorem prior_price [IsGalois ℚ K] [Profiles] [NeZero ℓ]
    (h : Shows J ρ r A symbol) (hu : ∀ i l x, J i l x ≤ 1)
    (sub : ∀ v ∈ points K S, F₀.panelCuts v.resPrime ⊆ cuts v)
    (ha : ∀ v ∈ points K S, Jets.Available v (Q v))
    (hc : deep J S Q Y G) (hG : 1 ≤ G) (hs : Active.halfPower s ≤ G)
    (ht : (3:ℝ)^s.height ≤ G) (hη : Pitch η) (hp : 2*s.height*η ≤ ε)
    (hl : Real.log ℓ ≤ (G:ℝ)^45)
    (he : ∀ v ∈ distant p b V hh Z, v.abv (discr K) = 1 ∧ v ∉ points K S)
    (v : FinPlace K) (hv : v ∈ points K S ∪ distant p b V hh Z)
    (L : ScaledModel v (exp (Z.cand p b))) :
    let W := D.batch p b V β A₀ x r
    let T := times V hh Z (Tuning.time G) (Tuning.high G) (Tuning.span G)
    let a := priorScale p b V hh Z S G v
    L.testPrice.cost ((W.prior T ℓ).scale a) ≤
      a * W.total T ℓ - I.mass * Fintype.card m * D.awardAt p b V β hh Z J ρ S Q Y hm ℓ v +
        L.testPrice.cost ((W.fixed T).scale a) := by

  dsimp only [awardAt,priorScale]
  have h₁ : (1:ℝ) ≤ G := by exact_mod_cast hG
  have h₀ : 0 < G := hG
  have hq := (Tuning.priorDepth_range hG hs (points K S) (distant p b V hh Z) v).1
  have hn := mul_nonneg hq.le (show 0 ≤ Tuning.span G by unfold Tuning.span; positivity)
  rw [mem_union] at hv
  rcases hv with hv|hv
  · rw [ite_eq_left hv]
    have hl' := Tuning.priorDepth_near (s:=s) (remote:=distant p b V hh Z) hv h₀
    refine D.near_price p b V β A₀ x r hh Z J ρ _ L h hu (sub v hv) (ha v hv)
      (by rw [hl'.1]; exact fun i => (hc v hv i).1)
      (by rw [hl'.2]; exact fun i => (hc v hv i).2 ℓ hl) hη hp hn ?_
    rw [hl'.1,hl'.2]
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    simpa [←pow_succ'] using pow_le_pow_right₀ h₁ (show 61 ≤ 110 by decide)
  · rw [ite_eq_right (he v hv).2]
    have hd : Disjoint (points K S) (distant p b V hh Z) :=
      disjoint_left.mpr fun v hv h => (he v h).2 hv
    exact D.remote_price p b V β A₀ x r hh Z J ρ _ hm L h (he v hv).1
      (Tuning.priorDepth_remote hv hd h₀).ge hn

#print axioms prior_price
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
