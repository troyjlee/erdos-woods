import SelectedArchiveSwitch

/-! # Simultaneous flag readings obtained from the switched tests -/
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

local notation "pair" => switch A R
local notation "rev0" => revenue M₀
local notation "rev1" => revenue M₁
local notation "rows" => bridge M₂ F
local notation "inter" => revenue M₀ + revenue M₁ + bridge M₂ F
open Discount.Exchange

theorem Paired.combined (M : Paired L M₀ M₁ M₂)
    (hB : ActsByBlocks B F)
    {z : W.Val (fun _ => (X × Z) × (X × Z))}
    (hz : (pair).Mixed L (rev0 + rev1 + rows) 0 W z) (a : α × m) :
    Jet.basisTaps W M₀.cut (M₀.d a) M₀.U B (increments F M₀.t)
      (dataAt M₀ (left W z) a + dataAt M₁ (right W z) a) := by
  have he := ((pair).mixed_iff W).mp hz
  rw [Test.read_add, World.sees_sup] at he
  have hf := he.2.1.2
  have ht := (sees_bridge M₂ F B hB hf.assigns).mp hf a
  rw [M.cut₂,M.d₂,M.step,M.time] at ht
  convert ht using 1
  funext i ω
  exact (M.pair a (z i ω).1 (z i ω).2).symm

omit [Fintype γ] in
theorem from_basis {c : Cut} {d u : ℝ} {t : Column N → ℝ}
    {x y : W.Val (fun _ => Jet.Inputs K γ (Column N))}
    (h : Jet.basisTaps W c d u B t (x+y)) (hy : Jet.basisTaps W c d u B t y) :
    Jet.basisTaps W c d u B t x := by
  constructor
  · intro j
    have he := (h.1 j).sub (hy.1 j)
    convert he using 1
    funext i ω
    simp
  · intro j
    have he := (h.2 j).sub (hy.2 j)
    convert he using 1
    funext i ω
    simp [mul_add,sum_add_distrib]

#print axioms Paired.combined
end ErdosWoods.Comparison.Orders.Tree.Polar
