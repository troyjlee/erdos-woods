import SpectralMachinePrior

/-!
# The base observations recover exactly the original readings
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
  {R : Type} [Fintype R] {xa : α → m → R → X → 𝓞 K}
  (hx : ∀ a k i, A.Typed I (xa a k i))
  (σ : Gal(K/ℚ)) (W : Matrix R R (𝓞 K)) (d : α → ℝ) (h : R → ℝ)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable [DecidableEq R]

theorem posts_invertible (hm : W.det ≠ 0) :
    (posts (fun a k => applyRows_typed (hx a k) W) d 0).read L =
       (posts hx d 0).read L := by
  let hy := fun a k => applyRows_typed (hx a k) W
  apply le_antisymm
  · apply (posted hy).mpr
    exact fun a k => rows_all (fun i => (posted hx).mp le_rfl a k i) W
  · apply (posted hx).mpr
    intro a k i
    apply invertible_visible hm _ i
    exact fun j => (posted hy).mp le_rfl a k j

omit [DecidableEq R] in
theorem turned_posts :
    (posts (turned_typed hx σ) d h).read L = (posts hx d h).read L := by
  simp only [read_posts,show turned σ xa =
    fun a k i x => σ⁻¹ • xa a k i x from rfl,see_automorphism]

#print axioms posts_invertible
#print axioms turned_posts

end ErdosWoods.Comparison.Orders.Tree.Polar
