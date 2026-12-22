import SpectralMainRows

/-!
# Charge bounded companions on the shorter branch
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical
variable {I X : Type} [Fintype I]
  {W : (X → ℕ) → ℝ} {T δ : ℝ} {c : I → X → ℕ} {core : Set X}
  {M k a l b m Z K d C : ℕ}

def extraCost (T δ : ℝ) (C m k a d : ℕ) :=
  allowance C m ^ 2 * (2*δ * pureRate k a) + 2^(k+1) * 4 * T * (d:ℝ)^2

def mainRate (T δ : ℝ) (K k a : ℕ) :=
  T / ((2^k-1:ℕ):ℝ) / K + 2*δ*(pureRate k a + 2)

def auxRate (T δ : ℝ) (K k a : ℕ) :=
  (2^(k+1) * 4 + 3) * T / (K:ℝ)^2 + 2*δ*(pureRate k a + 2)

theorem extra_cost (hk : 1 ≤ k) (hs : Z = (2^k-1)*2^l)
    (hz : (Z:ℝ) ≤ allowance C m) (hb : 2^b ≤ 2*d) (ht : 0 ≤ T) (he : 0 ≤ δ) :
    2^(k+1) * (2^a * (2:ℝ)^l)^2 * δ + 2^(k+1) * ((2:ℝ)^b)^2 * T ≤
      extraCost T δ C m k a d := by
  have hl : (2:ℝ)^l ≤ allowance C m := by
    refine le_trans ?_ hz
    have hp : k < 2^k := Nat.lt_two_pow_self
    rw [hs]
    exact_mod_cast (Nat.le_mul_of_pos_left (2^l) (by omega : 0 < (2:ℕ)^k-1))
  have hc : (2:ℝ)^b ≤ 2*d := by exact_mod_cast hb
  unfold extraCost pureRate
  refine add_le_add ?_ ?_
  · calc
      _ ≤ 2^(k+1)*(2^a*allowance C m)^2 * δ := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2^(k+1)*(2*(d:ℝ))^2 * T := by gcongr
      _ = _ := by ring

namespace Ledger
variable (L : Ledger W c core T δ)
include L

theorem extra_rows {q : I → ℕ} {e f : X → ℕ}
    (hq : ∀ i, q i ≤ M) (hd : ∀ x, e x ≤ d) (h₀ : ∀ x ∉ core, e x = 0)
    (hf : ∀ x, f x = sample c q x + e x)
    (hk : 1 ≤ k) (hs : Z = (2^k-1)*2^l)
    (hz : (Z:ℝ) ≤ allowance C m) (hn : M * Fintype.card I ≤ 2^a * 2^l)
    (hb : d ≤ 2^b) (hu : 2^b ≤ 2*d) :
    Realized W (twoDepth a l b k) f (extraCost T δ C m k a d) := by
  obtain ⟨v,hv,hp,he⟩ := L.null_rows hq hn
  let u : X → ℕ := 0
  refine ⟨deposit u v (bits b e),
    deposit_small u v (bits b e) (fun _ => Nat.zero_le _) hv (bit_bound _),?_,?_⟩
  · intro x
    rw [deposit_sum,he,bits_sum hd hb,hf]
    simp [u]
  refine (deposit_cost k u v (bits b e) W hp (L.bit_price h₀)).trans ?_
  rw [show W u = 0 from L.zero,mul_zero,zero_add]
  exact extra_cost hk hs hz hu L.bound L.tolerance

#print axioms extra_rows
end Ledger
end ErdosWoods.Comparison.Orders.Null
