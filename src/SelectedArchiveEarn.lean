import SelectedArchiveBroadcast
import SelectedArchiveTuple
import SelectedArchiveFree

/-! # The full packet portal at a finite place -/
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

open Jets
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
  {T : Frame L.series P b} {Ω J : Type} {R₀ : Jet.Panels (v:=v) P Ω}
  {U : Jet.Channels R₀ γ J} {Y : γ → Column N → 𝓞 K}

def quotientCost (M : Machine K (A.prod R) (α × m) γ N) (e : ℕ) (a : α × m) :=
  M.cut.J.mass * (M.prefixDepth - M.d a) * Real.log (Nat.card (Jet.Operands K γ (Column N) e))

def discount (M₀ M₁ M₂ : Machine K (A.prod R) (α × m) γ N)
    (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))) (L : ScaledModel v κ)
    (e : ℕ) (gain : ℝ) (a : α × m) :=
  Jet.Rebate (switch A R) (revenue M₀ + revenue M₁ + bridge M₂ F) 0 L
    (Jet.extra (c:=M₁.cut) (M₁.typed a) (M₀.modulus*e) M₀.prefixDepth)
    (quotientCost M₀ e a) (M₀.cut.J.mass*gain)

variable {e h n : ℕ} [NeZero M₀.modulus] [NeZero e] [NeZero h] [NeZero n]

theorem Paired.discount_from (M : Paired L M₀ M₁ M₂)
    (hB : ActsByBlocks B F) (hk : 0 < κ) (hx : Released M₀ Y U hk) (hT : Ready T)
    (a : α × m) (hd : 0 ≤ M₀.d a) (hD : 0 ≤ M₀.U) (hH : M₀.U ≤ M₀.prefixDepth - M₀.d a)
    (hδ : ∀ i, 0 ≤ increments F M₀.t i) (hc : U.Covers b)

    (flat : ∀ i ∈ R₀.parts, (Strip.rect b (R₀.band i) M₀.prefixDepth).Flat
      (R₀.band i) M₀.prefixDepth)
    (hh : v.resPrime.val^b.n ∣ n) (hl : h ∣ v.resPrime.val^b.n) (he : h ∣ e) (hn : e ∣ n)
    {gain : ℝ}
    (hp : let H := M₀.prefixDepth - M₀.d a
      gain ≤ (Jet.portal M₀.modulus hh hl Y B (increments F M₀.t) H M₀.U
        (U.separate T M₀.cut.J (fun _ => H))).cap -
        H * Real.log (Nat.card (Jet.Operands K γ (Column N) M₀.modulus))) :
    discount M₀ M₁ M₂ F L e gain a := by
  have hy : (A.prod R).Typed M₀.cut.I (M₁.signal a) := by rw [←M.cut₁]; exact M₁.typed a
  have hw := U.rebate_each T (M₀.typed a) hy hk hd hD hH hδ hc
    (by rw [add_sub_cancel]; exact flat) hh hl he hn
    (fun W z hz => M.coupled_at hB hk hx hz hT a) hp
  have eq : Jet.extra (c:=M₀.cut) hy (M₀.modulus * e) M₀.prefixDepth =
      Jet.extra (c:=M₁.cut) (M₁.typed a) (M₀.modulus * e) M₀.prefixDepth := by
    simp [Jet.extra,Test.tap,M.cut₁]
  rw [add_sub_cancel,eq] at hw
  exact hw


def incrementTest (M : Machine K (A.prod R) (α × m) γ N)
    (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j))) :=
  M.Y.localTest (fun i => F i.2)

def supplemented (M : Machine K (A.prod R) (α × m) γ N) (e : ℕ) :=
  revenue M + tuple M (M.modulus*e) M.prefixDepth

omit [NeZero M₀.modulus] in
theorem Paired.exchange [L.WindowLaws] (M : Paired L M₀ M₁ M₂)
    (hB : ActsByBlocks B F) (e : ℕ) (gain : ℝ)
    (h : ∀ a, discount M₀ M₁ M₂ F L e gain a) :
    L.testPrice.cost (inspect M₀ F) + L.testPrice.cost (supplemented M₁ e) +
      (M₀.cut.J.mass * Fintype.card m * Fintype.card α * gain -
        ∑ a, quotientCost M₀ e a) ≤
    L.testPrice.cost (interleaved M₀ M₁ M₂ (incrementTest M₂ F) + priorTest M₀) := by
  obtain ⟨D,hD⟩ := M.restores hB
  have k := Jet.Rebate.free hD M.recovered _ _ _ h
  rw [interleaved_add,supplemented,tuple,M.width,M.modulus]
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul] at k
  rw [show M₀.cut.J.mass * Fintype.card m * Fintype.card α * gain =
    ((Fintype.card α:ℝ) * Fintype.card m) * (M₀.cut.J.mass * gain) by ring]
  exact k

#print axioms Paired.exchange
end ErdosWoods.Comparison.Orders.Tree.Polar
