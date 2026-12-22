import SelectedArchiveEarn
import OrdersAverages
/-! # Finite schedules of portal gains and reductions -/
set_option autoImplicit false
set_option maxHeartbeats 700000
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

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series}

variable {Z : Type} [Fintype Z] [Nonempty Z] {R : Env Z}
  {M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N}
  {F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))}
  {B : Matrix (Column N) (Column N) (𝓞 K)}

variable (M₀ M₁ M₂) (e : ℕ)
    {u : ℚ} {r₀ : Radicals u K}
    {ι : Type} [Fintype ι] {D : ι → ℕ} {J : ι → Type} [∀ i, Fintype (J i)]
    (C : Bench r₀ (A.prod R) D J)

/-- The finite entries charged to an individual trial. All real numbers
are unnormalized. -/
structure Rates (M₀ : Machine K (A.prod R) (α × m) γ N)
    (C : Bench r₀ (A.prod R) D J) where
  fixed : Test K (A.prod R)
  fixed_taps : fixed.Taps
  flags : FinPlace K → (j : β) → Discount.Flag K (Symmetric.Rows (N j))
  depth : FinPlace K → ℝ
  cap : FinPlace K → ℝ
  gain : FinPlace K → ℝ
  pos : ∀ v, 0 < depth v
  le : ∀ v, depth v ≤ 1
  start : C.start = M₀.T + M₀.Y.direct 0
  act : ∀ v, C.flagged v = inspect M₀ (flags v)

def blanket (M₀ : Machine K (A.prod R) (α × m) γ N) :=
  basal M₀ + (differences M₀ + M₀.Y.direct 0)

def combinedTest (M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N)
    (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))) :=
  interleaved M₀ M₁ M₂ (incrementTest M₂ F)


omit [NumberField K] [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
lemma revenue_pure : (revenue M₀).Pure := by
  simp [revenue,basal,Jet.extra,priorTest,prefixExtra,Test.Pure,M₀.pure,M₀.basic.pure]

def Rates.reserve (Q : Rates M₀ C) : Bench.Reserve C where
  fixed := Q.fixed
  basic_fixed := Q.fixed_taps
  prior := priorTest M₀
  taps := blanket M₀
  join := Q.start.trans (machine_start M₀)
  pure := by simp [blanket,basal,differences,Family.direct,Jet.extra,Test.Pure]
  mixed v := combinedTest M₀ M₁ M₂ (Q.flags v)
  plain v := by
    rw [combinedTest,interleaved]
    have hp := revenue_pure M₁
    rw [revenue] at hp
    refine (Test.all_add _ _ _).mpr ⟨(Test.all_add _ _ _).mpr ⟨?_,hp⟩,?_⟩
    · simp [basal,Jet.extra]
    · simp [differences,incrementTest,Family.localTest]
  archive := revenue M₁
  basic := revenue_pure M₁
  enlarged := supplemented M₁ e
  ext := (Test.all_add _ _ _).mpr ⟨revenue_pure _,by simp [tuple,Jet.extra]⟩
  depth := Q.depth
  range v := ⟨(Q.pos v).le,Q.le v⟩
  positive := Q.pos
  cap := Q.cap
  overlap v := M₀.cut.J.mass * Fintype.card m * Fintype.card α * Q.gain v
  added := ∑ i, quotientCost M₀ e i

#print axioms Rates.reserve
end ErdosWoods.Comparison.Orders.Tree.Polar
