import SpectralPullRead

/-!
# Record the projected machine readings at the price system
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
    (P : System K)
variable {U : Type} [Fintype U] [Nonempty U] {E : Env U} {g : U → X}
    (hg : E.Local A g) (Q : Test K A)
    (M : Machine K E (α × m) γ N)
    [DecidableEq γ] [DecidableEq β]

structure Projects (P : System K) (M : Machine K E (α × m) γ N) : Prop where
  archive : ∀ L : ScaledModel P.v₀ 0,
    (basal M + priorTest M).read L = ((primeTest hx Q d).pull hg).read L
  direct : ∀ (y : β → ℝ) (L : ScaledModel P.v₀ 0),
    (M.T + M.Y.direct (fun i => y i.2)).read L =
      ((outbound hx (σ • stack Y 1) (primeTest hx Q d) d
        (graphDepth N u (fun i => t i - y i))).pull hg).read L

variable {ya : α → m → (γ ⊕ Column N) → U → 𝓞 K}
    (hy : ∀ a k i, E.Typed I (ya a k i)) (he : ∀ a k i, ya a k i = xa a k i ∘ g)
    {base old : Test K E} (hbase : base.Taps) (hold : old.Pure)

omit [Fintype X] [Nonempty X] in
include he in
theorem projects (hcover : ∀ L : ScaledModel P.v₀ 0,
      (prefixExtra (machine hy σ Y d t u ℓ w hbase hold)).read L ≤ (base + old).read L)
    (hcost : ∀ L : ScaledModel P.v₀ 0, (base + old).read L = (Q.pull hg).read L) :
    Projects hx σ Y d t u hg Q P (machine hy σ Y d t u ℓ w hbase hold) where
  archive L := pull_archive hy σ Y d t u ℓ w hbase hold L hx hg he Q (hcover L) (hcost L)
  direct y L := pull_direct hy σ Y d t u ℓ w hbase hold L hx hg he Q (hcover L) (hcost L) y

#print axioms projects

end ErdosWoods.Comparison.Orders.Tree.Polar
