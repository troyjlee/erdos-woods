import SelectedArchiveCombined

/-! # Recovery on giving the complete second sample at sufficiently large depth -/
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

omit [Fintype α] [Fintype m] [Fintype γ] [Fintype X] [Nonempty X] in
lemma fixed_rows (J : Machine K A (α × m) γ N) (a : α × m)
    {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x)
    {H : ℝ} (hx : W.At (up H) x)
    {d u : ℝ} {t : Column N → ℝ}
    (hc : J.cut = .full I)
    (h : d + u ≤ H) (ht : ∀ i, d + t i ≤ H) :
    Jet.basisTaps W J.cut d u B t (dataAt J x a) := by
  have hsig : W.Typed I (dataAt J x a) :=
    ha.typed (f:=fun _ => J.signal a) (.of_forall fun _ => by
      have he := J.typed a
      rw [hc] at he
      exact he)
  have full (g : Jet.Inputs K γ (Column N) → 𝓞 K) :
      W.HasTapMod J.cut H 0 (fun i ω => g (dataAt J x a i ω)) := by
    have hw := ha.zero.map (fun _ x => g (J.signal a x))
    apply (World.hasTapMod_iff_at ?_ hw).mpr (hx.map fun _ x => g (J.signal a x))
    rw [hc]
    exact hsig.map (fun _ => g)
  exact ⟨fun j => (full fun y => y.1 j).mono h,
    fun j => (full fun y => ∑ k, B j k * y.2 k).mono (ht j)⟩

local notation "pair" => switch A R
local notation "rev0" => revenue M₀
local notation "rev1" => revenue M₁
local notation "rows" => bridge M₂ F
local notation "inter" => revenue M₀ + revenue M₁ + bridge M₂ F
open Discount.Exchange

def inspect (M₀ : Machine K (A.prod R) (α × m) γ N)
    (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))) :=
  M₀.T + M₀.Y.localTest (fun i => F i.2)

theorem Paired.restores (M : Paired L M₀ M₁ M₂)
    (hB : ActsByBlocks B F) :
    ∃ H, (pair).Restores (rev0 + rev1 + rows) 0 (inspect M₀ F) L H := by
  have h : ∀ᶠ H : ℝ in atTop, ∀ a, M₀.d a + M₀.U ≤ H :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have ht : ∀ᶠ H : ℝ in atTop, ∀ a j, M₀.d a + increments F M₀.t j ≤ H :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨H,hH,hH'⟩ := (h.and ht).exists
  refine ⟨H,fun W z hz hZ => ?_⟩
  rw [show inspect M₀ F = revenue M₀ + bridge M₀ F by
    rw [inspect,machine_T,revenue,bridge]
    ac_rfl,Test.read_add,World.sees_sup]
  refine ⟨M.original hz,(sees_bridge _ _ _ hB hz.assigned.1).mpr fun i => ?_⟩
  refine from_basis (M.combined hB hz i) ?_
  rw [← M.cut₁]
  exact fixed_rows _ _ hz.assigned.2 hZ (M.cut₁.trans M.cut.choose_spec) (hH i) (hH' i)

#print axioms Paired.restores
end ErdosWoods.Comparison.Orders.Tree.Polar
