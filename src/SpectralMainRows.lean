import SpectralThresholds

/-!
# One realization for all full and pure packets
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical
variable {I X : Type} [Fintype I]
  {W : (X → ℕ) → ℝ} {T δ : ℝ} {c : I → X → ℕ} {core : Set X}
  {M k a l b m Z K d C : ℕ}

def Realized (W : (X → ℕ) → ℝ) (s : Shape) (q : X → ℕ) (price : ℝ) :=
  ∃ g : s.Leaf → X → ℕ, (∀ i x, g i x ≤ 1) ∧ (∀ x, ∑ i, g i x = q x) ∧
    (∑ i, W (g i) / s.share i) ≤ price

theorem Realized.mono {s : Shape} {q : X → ℕ} {u v : ℝ} (h : Realized W s q u)
    (hp : u ≤ v) : Realized W s q v := by
  obtain ⟨g,h₀,h₁,h₂⟩ := h
  exact ⟨g,h₀,h₁,h₂.trans hp⟩

namespace Ledger
variable (L : Ledger W c core T δ)
include L

theorem main_rows {q : I → ℕ} {u f : X → ℕ} {B : ℝ}
    (hq : ∀ i, q i ≤ M) (hu : ∀ x, u x ≤ 1) (h₀ : ∀ x ∉ core, u x = 0)
    (hB : 0 ≤ B) (hc : W u ≤ B) (hf : f = sample c q + Z • u)
    (hm : (M:ℝ) ≤ allowance C m) (hk : 1 ≤ k) (hs : Z = (2^k-1)*2^l)
    (hz : (Z:ℝ) ≤ allowance C m) (hn : M * Fintype.card I ≤ 2^a * 2^l)
    (b : ℕ) :
    Realized W (twoDepth a l b k) f
      (W f + allowance C m ^ 2 * excess B (2*δ) k a) := by
  obtain ⟨v,hv,hp,he⟩ := L.null_rows hq hn
  let z : Fin (2^b) → X → ℕ := fun _ => 0
  refine ⟨deposit u v z,deposit_small u v z hu hv (fun _ _ => Nat.zero_le _),?_,?_⟩
  · intro x
    rw [deposit_sum,he,hf,← hs]
    simp [z,add_comm]
  have h₁ : ∀ x ∉ core, (Z • u) x = 0 := by
    intro x hx; simp [h₀ x hx]
  have h₂ : ∀ x, (Z • u) x ≤ Z := by
    intro x
    simpa using Nat.mul_le_mul_left Z (hu x)
  have ht := difference_price L.tolerance hm hz (L.small M q hq)
    (L.mixed M q hq (Z • u) h₁ Z h₂)
  rw [← hf,L.homogeneous] at ht
  have hδ := L.tolerance
  rw [add_comm,← sub_le_iff_le_add]
  refine dispersion_price hk hB (by positivity) hs hz hc
    (ht.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) ?_
  exact (deposit_cost k u v z W hp (T:=0) (fun _ => L.zero.le)).trans_eq (by rw [hs]; ring)

#print axioms main_rows
end Ledger
end ErdosWoods.Comparison.Orders.Null
