import SpectralMachineDirect

/-!
# Flagged taps as a graph test with a change of basis on each block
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

variable (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))

def flagDepth (u : ℝ) (t : β → ℝ) : γ ⊕ Column N → ℝ :=
  Sum.elim (fun _ => u) (fun j => t j.1 + (F j.1).weight j.2)

def ActsByBlocks : Prop :=
  ∀ z : Column N → 𝓞 K, ∀ i k, ∑ j, B ⟨i,k⟩ j * z j =
    ∑ l, (F i).basis k l * z ⟨i,l⟩

omit [Fintype X] [Nonempty X] [DecidableEq β] in
theorem machine_local (hB : ActsByBlocks B F) :
    differences M₀ + (M₀).Y.localTest (fun j => F j.2) =
      posts (fun a k => applyRows_typed (turned_typed hx σ a k) (stack Y B)) d
        (flagDepth F u t) := by
  simp only [differences,Family.localTest,posts,Fintype.sum_prod_type,←sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    apply tap_same
    · rfl
    · exact (stack_difference σ Y B a k i).symm
    · rfl
    · rfl
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    apply tap_same
    · rfl
    · exact ((stack_flag σ Y B a k ⟨i,j⟩).trans
        (funext fun x => hB (packed σ Y xa (a,k) x).2 i j)).symm
    · rfl
    · exact add_assoc _ _ _

#print axioms machine_local

end ErdosWoods.Comparison.Orders.Tree.Polar
