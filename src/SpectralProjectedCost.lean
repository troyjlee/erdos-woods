import SpectralProjects

/-!
# Price the projected start, reduced test and reserve archive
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

include h₂ in
theorem Projects.reserve_cost :
    P.C.cost (basal M' + priorTest M') = P.C.cost (primeTest hz J d) :=
  (P.C_transfer.cost_congr h₂.archive).trans (P.C_transfer.cost_snd _)

include h₁
theorem Projects.direct_cost (y : β → ℝ) :
    P.C.cost (M.T + M.Y.direct (fun i => y i.2)) =
      P.C.cost (outbound hx (σ • stack Y 1) (primeTest hx Q d) d
        (graphDepth N u (fun i => t i - y i))) :=
  (P.C_transfer.cost_congr (h₁.direct y)).trans (P.C_transfer.cost_fst _)

theorem Projects.start_cost :
    P.C.cost (M.T + M.Y.direct 0) =
      P.C.cost (outbound hx (σ • stack Y 1) (primeTest hx Q d) d (graphDepth N u t)) := by
  simpa only [Pi.zero_apply,sub_zero] using! h₁.direct_cost 0

#print axioms Projects.reserve_cost
#print axioms Projects.start_cost

end ErdosWoods.Comparison.Orders.Tree.Polar
