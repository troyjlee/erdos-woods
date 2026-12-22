import SpectralGraphPull

/-!
# Transfer the actual archive and graph observations between environments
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

variable {U : Type} [Fintype U] [Nonempty U] {E : Env U}
    {ya : α → m → (γ ⊕ Column N) → U → 𝓞 K} (hy : ∀ a k i, E.Typed I (ya a k i))
    {g : X → U} (hg : A.Local E g)
    (he : ∀ a k i, xa a k i = ya a k i ∘ g) (Q : Test K E)
    (hcover : (prefixExtra (machine hx σ Y d t u ℓ w hbase hold)).read L ≤
      (base + old).read L)
    (hcost : (base + old).read L = (Q.pull hg).read L)
include he hcover hcost

omit [Fintype U] [Nonempty U] in
theorem pull_archive :
    let M := machine hx σ Y d t u ℓ w hbase hold
    (basal M + priorTest M).read L = ((primeTest hy Q d).pull hg).read L := by
  exact (observed_archive hx σ Y d t u ℓ w hbase hold L _ hcover hcost).trans
    (congrArg (Test.read L) (prime_pull hy d hx hg he Q))

omit [Fintype U] [Nonempty U] in
theorem pull_direct (y : β → ℝ) :
    let M := machine hx σ Y d t u ℓ w hbase hold
    (M.T + M.Y.direct (fun i => y i.2)).read L =
      ((outbound hy (σ • stack Y 1) (primeTest hy Q d) d
        (graphDepth N u (fun i => t i - y i))).pull hg).read L := by
  exact (observed_direct hx σ Y d t u ℓ w hbase hold L _ hcover hcost y).trans
    (congrArg (Test.read L) (graph_pull hy _ d _ hx hg he Q))

#print axioms pull_archive
#print axioms pull_direct

end ErdosWoods.Comparison.Orders.Tree.Polar
