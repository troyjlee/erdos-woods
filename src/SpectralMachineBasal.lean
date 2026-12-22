import SpectralStackSignals

/-!
# Basal taps record the complete difference and column vectors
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

omit [Fintype X] [Nonempty X] [Fintype α] [Fintype m] [Fintype γ] [Fintype β]
  [DecidableEq γ] [DecidableEq β] [NumberField K] in
theorem tap_same {T U : Tap K A} (hc : T.cut = U.cut) (hx : T.x = U.x)
    (hm : T.m = U.m) {r s : ℝ} (hr : r = s) : Test.tap T r = Test.tap U s := by
  rw [Tap.ext hc hx hm,hr]

omit [Fintype X] [Nonempty X] in
theorem machine_basal :
    (∑ i, Jet.extra (c:=(M₀).cut) ((M₀).typed i) 0 ((M₀).d i)) =
      posts (fun a k => applyRows_typed (turned_typed hx σ a k) (stack Y 1)) d 0 := by
  rw [Fintype.sum_prod_type,posts]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  rw [Jet.extra,Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    apply tap_same
    · rfl
    · exact (stack_difference σ Y 1 a k i).symm
    · rfl
    · exact (add_zero _).symm
  · refine sum_congr rfl fun i _ => ?_
    apply tap_same
    · rfl
    · exact (stack_column σ Y a k i).symm
    · rfl
    · exact (add_zero _).symm

#print axioms machine_basal

end ErdosWoods.Comparison.Orders.Tree.Polar
