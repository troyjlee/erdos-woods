import SpectralTurnedPosts
import SpectralGraphRows

/-!
# The two blocks of a graph test after decoding
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Metric
variable {K : Type} [Field K] [NumberField K] {I : Sector}
  {α m : Type} [Fintype α] [Fintype m]
  {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}
  {xa : α → m → (γ ⊕ Column N) → X → 𝓞 K}
  (hx : ∀ a k i, A.Typed I (xa a k i))
  (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)

variable (d : α → ℝ) (t : β → ℝ) (u : ℝ) (ℓ : ℕ) (w : ℝ)
    {base old : Test K A} (hbase : base.Taps) (hold : old.Pure)

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable [DecidableEq γ] [DecidableEq β]
    (B : Matrix (Column N) (Column N) (𝓞 K))

omit [Fintype X] [Nonempty X] [Fintype α] [Fintype m]
omit [DecidableEq β] in
theorem stack_difference (a : α) (k : m) (i : γ) :
    applyRows (stack Y B) (turned σ xa a k) (.inl i) =
      fun x => (packed σ Y xa (a,k) x).1 i := by
  funext x
  simp [applyRows,stack,Fintype.sum_sum_type,Matrix.one_apply,turned,
    packed,decode,sub_eq_add_neg,Finset.sum_apply]

omit [DecidableEq β] in
theorem stack_flag (a : α) (k : m) (j : Column N) :
    applyRows (stack Y B) (turned σ xa a k) (.inr j) =
      fun x => ∑ z, B j z * (packed σ Y xa (a,k) x).2 z := by
  funext x
  simp [applyRows,stack,Fintype.sum_sum_type,turned,packed,decode,Finset.sum_apply]

theorem stack_column (a : α) (k : m) (j : Column N) :
    applyRows (stack Y 1) (turned σ xa a k) (.inr j) =
      fun x => (packed σ Y xa (a,k) x).2 j := by
  rw [stack_flag]
  simp [Matrix.one_apply]

#print axioms stack_difference
#print axioms stack_column

end ErdosWoods.Comparison.Orders.Tree.Polar
