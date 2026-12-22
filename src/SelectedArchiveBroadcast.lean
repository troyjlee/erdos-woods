import SelectedArchiveRestore
import OrdersDelivery

/-! # Deliver the selected marker at every shifted location used by the portal -/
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

def Released (M : Machine K (A.prod R) (α × m) γ N) (Y : γ → Column N → 𝓞 K)
    (U : Jet.Channels R₀ γ J) (hk : 0 < κ) : Prop :=
  ∀ a ∈ R₀.parts, ∀ i, ∀ j ∈ U.index a i, ∃ (τ : Gal(K/ℚ)) (I : Band),
    (U.slot j).2 = emb v τ ∧
    (∀ u ∈ R₀.band a, (v.resPrime.val : ℝ)^(U.slot j).1 * u ∈ I) ∧
    ∀ h, M.original Y h i ∈ deliveries (revenue M) M.cut.J κ τ (I.scale κ hk)
      (U.depth a i j) M.prefixDepth

omit [Fintype γ] in
lemma at_origin {c : Cut} {d : ℝ} {x : W.Val (fun _ => Jet.Inputs K γ (Column N))}
    (Y : γ → Column N → 𝓞 K) (h : Jet.accepts W c d 0 x) :
    SpectralBound.Tapped W c d 0 (fun i ω => Jet.joined Y (x i ω)) :=
  fun j => (h.1 j).add <| World.hasTapMod_pointwise_sum (s:=univ)
    (x:=fun k i ω => Y j k * (x i ω).2 k) (fun k _ => (h.2 k).mul_left _)

theorem Paired.coupled_at (M : Paired L M₀ M₁ M₂)
    (hB : ActsByBlocks B F) (hk : 0 < κ) (h : Released M₀ Y U hk)
    {z : W.Val (fun _ => (X × Z) × (X × Z))}
    (hz : (pair).Mixed L (rev0 + rev1 + rows) 0 W z)
    (hT : Ready T) (a : α × m) :
    Jet.Coupled U T W M₀.cut (M₀.d a) (M₀.prefixDepth - M₀.d a) M₀.modulus Y M₀.U
      B (increments F M₀.t) (dataAt M₀ (left W z) a) (dataAt M₁ (right W z) a) := by
  have hl := (sees_revenue M₀ hz.assigned.1).mp (M.original hz)
  have hr := (sees_revenue M₁ hz.assigned.2).mp (M.recovered _ z hz)
  rw [M.cut₁,M.d₁,M.width,M.modulus] at hr
  refine ⟨hl.1 a,hr.1 a,by rw [add_sub_cancel]; exact hl.2.2 a,
    by rw [add_sub_cancel]; exact hr.2.2 a,M.combined hB hz a,at_origin Y (hl.1 a),?_⟩
  rw [add_sub_cancel]
  intro u hu i j hj
  obtain ⟨τ,I,he,hi,hg⟩ := h u hu i j hj
  exact ⟨τ,I,he,hi,fun _ => supplied (hg a) hT (M.original hz)⟩

#print axioms Paired.coupled_at
end ErdosWoods.Comparison.Orders.Tree.Polar
