import SpectralDeposit
import SelectedNullLedger

/-!
# Encode each bounded core difference by threshold indicators
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical
variable {I X : Type} [Fintype I]
  {W : (X → ℕ) → ℝ} {T δ : ℝ} {c : I → X → ℕ} {core : Set X}
  {M k a l b m Z K d C : ℕ}

theorem depth_for {d : ℕ} (hd : 0 < d) : ∃ b : ℕ, d ≤ 2^b ∧ 2^b ≤ 2*d := by
  have h : ∃ b : ℕ, d ≤ 2^b := ⟨d,Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases he : Nat.find h with
  | zero => simp;omega
  | succ b =>
    have h' : ¬d ≤ 2^b := Nat.find_min h (show b < Nat.find h by omega)
    rw [pow_succ]; omega

def bits (b : ℕ) (e : X → ℕ) (i : Fin (2^b)) (x : X) :=
  if i.val < e x then 1 else 0

theorem bit_bound (e : X → ℕ) (i : Fin (2^b)) (x : X) : bits b e i x ≤ 1 := by
  unfold bits; split <;> decide

theorem bits_sum {e : X → ℕ} (he : ∀ x, e x ≤ d) (hb : d ≤ 2^b) (x : X) :
    ∑ i, bits b e i x = e x := by
  unfold bits
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < e x then (1:ℕ) else 0),← sum_filter]
  have hs : (range (2^b)).filter (· < e x) = range (e x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := he x
    omega
  simp [hs]

namespace Ledger
variable (L : Ledger W c core T δ)
include L

theorem zero : W 0 = 0 := by simpa using L.homogeneous 0 0

theorem bit_price {e : X → ℕ} (h : ∀ x ∉ core, e x = 0) (i : Fin (2^b)) :
    W (bits b e i) ≤ T := by
  simpa using L.basic (bits b e i) (by intro x hx; simp [bits,h x hx]) 1 (bit_bound _ _)

theorem null_rows {q : I → ℕ} (hq : ∀ i, q i ≤ M)
    (hn : M * Fintype.card I ≤ 2^a * 2^l) :
    ∃ v : Fin (2^a * 2^l) → X → ℕ, (∀ j x, v j x ≤ 1) ∧ (∀ j, W (v j) ≤ δ) ∧
      ∀ x, ∑ j, v j x = sample c q x := by
  exact impulses c L.bit q hq hn W fun p h => by
    simpa using (le_abs_self _).trans (L.small 1 p h)

#print axioms bit_price
end Ledger
end ErdosWoods.Comparison.Orders.Null
