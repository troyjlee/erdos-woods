import SpectralMachineBasal

/-!
# Group the difference and direct taps into one graph test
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

local notation "M₀" => (machine hx σ Y d t u ℓ w hbase hold)

def graphDepth (N : β → ℕ) (u : ℝ) (t : β → ℝ) : γ ⊕ Column N → ℝ :=
  Sum.elim (fun _ => u) (fun j => t j.1)

def differences (M : Machine K A (α × m) γ N) :=
  ∑ i, ∑ j, Test.tap (M.difference i j) (M.d i + M.U)

omit [Fintype X] [Nonempty X] in
theorem machine_direct :
    differences M₀ + (M₀).Y.direct 0 =
      posts (fun a k => applyRows_typed (turned_typed hx σ a k) (stack Y 1)) d
        (graphDepth N u t) := by
  simp only [differences,Family.direct,posts,Fintype.sum_prod_type,←sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    apply tap_same
    · rfl
    · exact (stack_difference σ Y 1 a k i).symm
    · rfl
    · rfl
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    apply tap_same
    · rfl
    · exact (stack_column σ Y a k ⟨i,j⟩).symm
    · rfl
    · exact sub_zero _

#print axioms machine_direct

end ErdosWoods.Comparison.Orders.Tree.Polar
