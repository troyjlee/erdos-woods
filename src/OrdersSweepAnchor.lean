import OrdersSweepBands

/-!
# Choosing a seam outside all scheduled log-frequency intervals
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone Jets
open NumberField Real Finset
open scoped Classical
variable {p : Nat.Primes} {A Y : Type} [Fintype A] [Fintype Y]
variable {t : Y → ℝ} {H : ℝ}


structure Simple (p : Nat.Primes) (t : Y → ℝ) (H : ℝ) : Prop where
  unique (i j) (x y : ℝ) (m : ℤ) :
    x ∈ Set.Icc 0 H → y ∈ Set.Icc 0 H →
    (t i+x) - (t j+y) = m*log p.val → i = j ∧ x = y

structure Seam (p : Nat.Primes) (t : Y → ℝ) (H : ℝ) where
  origin : ℝ
  index : Y → ℕ
  early : ∀ i, origin ≤ t i - index i * log p.val
  late : ∀ i, t i - index i * log p.val + H ≤ origin + log p.val

theorem Simple.seam (hs : Simple p t H) : Nonempty (Seam p t H) := by
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨⟨0,fun _ => 0,isEmptyElim,isEmptyElim⟩⟩
  | inr h =>
    obtain ⟨i,_,hi⟩ := univ.exists_min_image t univ_nonempty
    let n j := ⌊(t j - t i)/log p.val⌋₊
    have hp := log_prime_pos p
    have ht (j) : t j - t i < (n j+1)*log p.val :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    have he (j) : t i ≤ t j - n j * log p.val := by
      have hw : n j * log p.val ≤ t j - t i :=
        (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hi j (mem_univ _))) hp.le))
      linarith only [hw]
    refine ⟨⟨t i,n,he,?_⟩⟩
    intro j
    by_contra! hn
    let x := (n j+1) * log p.val - (t j-t i)
    have hx : 0 < x := sub_pos.mpr (ht j)
    have hx' : x ≤ H := by unfold x;linarith only [hn]
    obtain ⟨_,h'⟩ := hs.unique j i x 0 (n j+1)
      ⟨hx.le,hx'⟩ ⟨le_rfl,hx.le.trans hx'⟩ (by push_cast; unfold x; ring)
    exact hx.ne' h'

#print axioms Simple.seam
end ErdosWoods.Comparison.Orders.Tree.Sweep
