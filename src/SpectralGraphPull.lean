import SpectralMachineRead

/-!
# Pull a base or a graph test to the common environment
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

variable {U : Type} [Fintype U] [Nonempty U] {E : Env U}
    {ya : α → m → R → U → 𝓞 K} (hy : ∀ a k i, E.Typed I (ya a k i))
    {g : U → X} (hg : E.Local A g)
    (he : ∀ a k i, ya a k i = xa a k i ∘ g) (Q : Test K A)

omit [NumberField K] [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
include he

theorem prime_pull :
    primeTest hy (Q.pull hg) d = (primeTest hx Q d).pull hg := by
  simp only [primeTest,map_add,posts_pull hx hy hg he]

theorem graph_pull :
    outbound hy W (primeTest hy (Q.pull hg) d) d h =
    (outbound hx W (primeTest hx Q d) d h).pull hg := by
  rw [outbound,outbound,prime_pull hx d hy hg he,map_add]
  congr 1
  refine posts_pull _ _ hg ?_
  intro a k i
  funext x
  simp [applyRows,he,Finset.sum_apply]

#print axioms graph_pull

end ErdosWoods.Comparison.Orders.Tree.Polar
