import SelectedNullForecast
import SelectedNullImpulses

/-!
# Ledger for a fixed spectral energy and a finite null catalogue
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Filtration.Clip



variable {I X : Type} [Fintype I]

structure Ledger (W : (X → ℕ) → ℝ) (b : I → X → ℕ) (core : Set X) (T δ : ℝ) : Prop where
  bound : 0 ≤ T
  tolerance : 0 ≤ δ
  bit : ∀ i x, b i x ≤ 1
  homogeneous : ∀ (z : X → ℕ) (n : ℕ), W (n • z) = (n:ℝ)^2 * W z
  basic : ∀ (e : X → ℕ), (∀ x ∉ core, e x = 0) → ∀ n : ℕ, (∀ x, e x ≤ n) →
    W e ≤ T * (n:ℝ)^2
  small : ∀ M : ℕ, ∀ q : I → ℕ, (∀ i, q i ≤ M) → |W (sample b q)| ≤ δ * (M:ℝ)^2
  mixed : ∀ M : ℕ, ∀ q : I → ℕ, (∀ i, q i ≤ M) →
    ∀ (e : X → ℕ), (∀ x ∉ core, e x = 0) → ∀ n : ℕ, (∀ x, e x ≤ n) →
    |W (sample b q + e) - W (sample b q) - W e| ≤ δ * M * n

namespace Ledger
variable {W : (X → ℕ) → ℝ} {b : I → X → ℕ} {core : Set X} {T δ : ℝ}
  (L : Ledger W b core T δ) {M C m K d k a l Z : ℕ}
include L

theorem residual {q : I → ℕ} {e f : X → ℕ} (hq : ∀ i, q i ≤ M)
    (hb : ∀ x, e x ≤ d) (h₀ : ∀ x ∉ core, e x = 0)
    (hf : ∀ x, f x = sample b q x + e x) (hm : (M:ℝ) ≤ allowance C m)
    (hk : 0 < K) (hd : (K:ℝ) * d ≤ allowance C m) :
    W f ≤ allowance C m ^2 * tailRate T δ K := by
  have hd' : (d:ℝ) ≤ allowance C m :=
    (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ K by exact_mod_cast hk)).trans hd
  have hl := difference_price L.tolerance hm hd' (L.small M q hq)
    (L.mixed M q hq e h₀ d hb)
  have hp : f = sample b q + e := funext hf
  rw [hp]
  apply residual_price L.bound hd hk
  linarith only [L.basic e h₀ d hb,(abs_le.mp hl).2]

theorem offered {q : I → ℕ} {f : X → ℕ} {S : X → Prop} (hq : ∀ i, q i ≤ M)
    (hf : ∀ x, f x = sample b q x + if x ∈ core ∧ S x then Z else 0)
    (hm : (M:ℝ) ≤ allowance C m)
    (hk : 1 ≤ k) (hs : Z = (2^k-1)*2^l) (hz : (Z:ℝ) ≤ allowance C m)
    (hn : M * Fintype.card I ≤ 2^a * 2^l) :
    ∃ g : (Canopy k a l).Leaf → X → ℕ,
      (∀ i x, g i x ≤ 1) ∧ (∀ x, ∑ i, g i x = f x) ∧
      (∑ i, W (g i) / (Canopy k a l).share i) - W f ≤
        allowance C m ^2 * excess T δ k a := by
  let u : X → ℕ := fun x => if x ∈ core ∧ S x then 1 else 0
  have hu (x : X) : u x ≤ 1 := by unfold u; split <;> decide
  have h₀ (x : X) (hx : x ∉ core) : u x = 0 := by simp [u,hx]
  have h' : f = sample b q + Z • u := by
    ext x
    simp [hf,u]
  obtain ⟨v,hv,hp,hc⟩ := impulses b L.bit q hq hn W (δ:=δ) fun p h => by
    simpa using (le_abs_self _).trans (L.small 1 p h)
  refine ⟨splitLeaf k a l u v,?_,?_,?_⟩
  · intro i x
    unfold splitLeaf
    cases encode k a l i with
    | inl j => exact hu x
    | inr j => exact hv j x
  · intro x
    rw [splitLeaf_sum,hc,← hs,h']
    simp [add_comm]
  have h₁ : ∀ x ∉ core, (Z • u) x = 0 := fun x hx => by simp [h₀ _ hx]
  have h₂ : ∀ x, (Z • u) x ≤ Z := by
    intro x
    simp [u]
    split <;> omega
  have ht := difference_price L.tolerance hm hz (L.small M q hq)
    (L.mixed M q hq (Z • u) h₁ Z h₂)
  rw [← h',L.homogeneous] at ht
  apply dispersion_price hk L.bound L.tolerance hs hz (u:=W u) _ ht
  · rw [hs]
    exact splitLeaf_cost k a l u v W hp
  · simpa using L.basic u h₀ 1 hu

#print axioms offered
#print axioms residual
end Ledger
end ErdosWoods.Comparison.Orders.Null
