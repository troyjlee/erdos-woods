import SpectralInterleaved
import SpectralMachineLowered

/-!
# The base price after absorbing the duplicate prefix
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



variable (Q : Test K A)
  (hcover : (prefixExtra (machine hx σ Y d t u ℓ w hbase hold)).read L ≤ (base + old).read L)
  (hcost : (base + old).read L = Q.read L)

theorem basal_read :
    (basal (machine hx σ Y d t u ℓ w hbase hold)).read L = (posts hx d 0).read L := by
  rw [basal,machine_basal]
  exact (posts_invertible (turned_typed hx σ) (stack Y 1) d L
    ((stack_any_det Y).trans_ne one_ne_zero)).trans (turned_posts hx σ d 0 L)

include hcover hcost in
theorem observed_archive :
    (basal (machine hx σ Y d t u ℓ w hbase hold) + priorTest (machine hx σ Y d t u ℓ w hbase hold)).read L = (primeTest hx Q d).read L := by
  have he : (priorTest (machine hx σ Y d t u ℓ w hbase hold)).read L = Q.read L :=
    (prior_read (machine hx σ Y d t u ℓ w hbase hold) L hcover).trans hcost
  rw [Test.read_add,primeTest,Test.read_add,sup_comm]
  exact congrArg₂ (· ⊔ ·) he (basal_read hx σ Y d t u ℓ w hbase hold L)

include hcover hcost in
theorem observed_direct (y : β → ℝ) :
    (((machine hx σ Y d t u ℓ w hbase hold)).T + ((machine hx σ Y d t u ℓ w hbase hold)).Y.direct (fun i => y i.2)).read L =
      (outbound hx (σ • stack Y 1) (primeTest hx Q d) d
        (graphDepth N u (fun i => t i - y i))).read L := by
  conv_rhs => rw [outbound,Test.read_add]
  rw [machine_T,show ∀ a b c d : Test K A, a+b+c+d = (a+c)+(b+d) by
    intros;ac_rfl,Test.read_add]
  refine congrArg₂ (· ⊔ ·)
    (observed_archive hx σ Y d t u ℓ w hbase hold L Q hcover hcost) ?_
  rw [machine_lowered]
  exact rotated_posts hx σ (stack Y 1) d _ L

#print axioms observed_archive
#print axioms observed_direct

end ErdosWoods.Comparison.Orders.Tree.Polar
