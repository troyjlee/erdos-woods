import SpectralProjectedCost

/-!
# The price of the interleaved taps is exactly the mixed test price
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

variable {Z : Type} [Fintype Z] [Nonempty Z] {A₀ : Env Z}
    {za : α → m → (γ ⊕ Column N) → Z → 𝓞 K} (hz : ∀ a k i, A₀.Typed I (za a k i))
    (Q : Test K A) (J : Test K A₀)
    (M M' : Machine K (A.prod A₀) (α × m) γ N)
    [DecidableEq γ] [DecidableEq β]
    (h₁ : Projects hx σ Y d t u Env.local_fst Q P M)
    (h₂ : Projects hz σ Y d t u Env.local_snd J P M')

variable {hx σ Y d t u P hz Q J M M'} [Profiles]

variable (base old : Test K (A.prod A₀)) (hbase : base.Taps) (hold : old.Pure)
    (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))
    (B : Matrix (Column N) (Column N) (𝓞 K))
    (hB : ActsByBlocks B F)

include h₁ h₂ hB

omit [Profiles] in
theorem Projects.mixed_cost :
    let M₂ := machine (both_typed hx hz) σ Y d t u ℓ w hbase hold
    P.C.cost (interleaved M M' M₂ (M₂.Y.localTest (fun i => F i.2)) + priorTest M) =
      P.C.cost (mixedTest hx hz (σ • stack Y B) (primeTest hx Q d) (primeTest hz J d)
        d (flagDepth F u t)) := by
  intro M₂
  refine P.C_transfer.cost_congr fun L => ?_
  rw [interleaved_add,mixedTest,separate]
  have hh := h₁.archive L
  have hh' := h₂.archive L
  have hp : ((basal M + priorTest M) + (basal M' + priorTest M')).read L =
      (separate (primeTest hx Q d) (primeTest hz J d)).read L := by
    rw [Test.read_add]
    conv_rhs => rw [separate,Test.read_add]
    exact congrArg₂ (· ⊔ ·) hh hh'
  conv_rhs => rw [Test.read_add]
  rw [Test.read_add]
  refine congrArg₂ (· ⊔ ·) hp ?_
  dsimp only [M₂]
  rw [machine_local (both_typed hx hz) σ Y d t u ℓ w hbase hold B F hB]
  exact rotated_posts (both_typed hx hz) σ _ _ _ L

#print axioms Projects.mixed_cost

end ErdosWoods.Comparison.Orders.Tree.Polar
