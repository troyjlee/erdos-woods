import SelectedArchiveRates

/-! # Passing one finite packet comparison into the global family -/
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

structure Funded (Q : Rates M₀ C) : Prop where
  prior : ∀ v ∈ C.small ∪ C.remote, ∀ L : ScaledModel v C.κ,
    L.testPrice.cost ((priorTest M₀).scale (Q.depth v)) ≤
      Q.cap v + L.testPrice.cost (Q.fixed.scale (Q.depth v))
  localPair : ∀ v ∈ C.small, ∀ L : ScaledModel v C.κ, Paired L M₀ M₁ M₂
  portal : ∀ v ∈ C.small, ∃ B, ActsByBlocks B (Q.flags v) ∧
    ∀ L : ScaledModel v C.κ, ∀ a, discount M₀ M₁ M₂ (Q.flags v) L e (Q.gain v) a

variable [Profiles] {Q : Rates M₀ C}

variable {M₀ M₁ M₂ e C}
theorem Funded.verified (h : Funded M₀ M₁ M₂ e C Q) :
    (Q.reserve M₀ M₁ M₂ e C).Checked := by
  refine ⟨h.prior,fun v hv L => ?_⟩
  rw [Q.act v]
  obtain ⟨B,hF,hc⟩ := h.portal v hv
  exact (h.localPair v hv L).exchange hF e (Q.gain v) (hc L)

def Funded.run (h : Funded M₀ M₁ M₂ e C Q)
    (total factor : ℝ) (hf : 0 ≤ factor) : Trial K where
  q := u
  root := r₀
  J := ι
  X := X × Z
  A := A.prod R
  N := D
  I := J
  bench := C
  reserve := Q.reserve M₀ M₁ M₂ e C
  checked := h.verified
  total := total
  factor := factor
  nonneg := hf

#print axioms Funded.run
end ErdosWoods.Comparison.Orders.Tree.Polar
