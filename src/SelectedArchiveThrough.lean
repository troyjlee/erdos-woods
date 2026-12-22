import SelectedArchiveRegisterBudget

/-! # Apply a precomputed reserve budget to the two active arithmetic machines -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))


variable {cuts : Finset ℝ}
  (Y : Haar.Division (Haar.base v.resPrime) cuts)
  {b : P.plan.In → ℝ} (R : P.Rigged b)
open Tree.Polar
variable {a : 𝓞 E} {t₀ : Index P.plan.process.grade → ℝ}
  {u : ℝ} {hu : 0 ≤ u} (J₀ : P.Session v D Ω hu t₀ (1*a))

open Cone WindowPrice
variable {α b₀ X₀ Z₀ : Type} [Fintype α] [Fintype b₀] [Fintype X₀] [Fintype Z₀]
    [Nonempty X₀] [Nonempty Z₀] {A₀ : Env X₀} {A₁ : Env Z₀}
    (M₀ M₁ M₂ : Machine E (A₀.prod A₁) (α × b₀) P.Packets P.Dimensions)
    {κ : ℝ} (hk : 0 < κ)

def supplies : Prop :=
  ∀ x : Board E F, ∀ j i, M₀.original R.Y j i ∈
    deliveries (revenue M₀) M₀.cut.J κ x.1⁻¹ (x.2.val.scale κ hk) (P.loadAt x i) M₀.prefixDepth

local instance slotOrder (v : FinPlace E) : LinearOrder (Jets.Slot v.resPrime E) :=
  linearOrderOfSTO WellOrderingRel

abbrev Credit (R : P.Rigged b) (H : ℕ) (hu : 0 ≤ u)
    (t₀ : Index P.plan.process.grade → ℝ) (v : FinPlace E)
    (D : DualPair v.resPrime r.coeff.val.toRingHom)
    {cuts : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) cuts) :=
  Report (P.threads v D.Q Y) R.Y (P.basisMatrix (r.integralFrame v).direct)
    (increments (P.localFlags hu v) t₀) (P.windfallAt R H v D Y t₀ u) H

theorem portal (sub : F.panelCuts v.resPrime ⊆ cuts)
    (ha : Available v D.Q)
    (h : P.Credit R H hu t₀ v D Y)
    {e : ℕ} [NeZero e] [NeZero M₀.modulus] (he : v.resPrime.val ^ h.digits ∣ e)
    (ht : M₀.t = t₀)
    (hf : P.supplies R M₀ hk)
    (hr : ∀ L : ScaledModel v κ, Paired L M₀ M₁ M₂)
    (hD : h.price ≤ M₀.U)
    (hd : ∀ a, 0 ≤ M₀.d a)
    (hw : ∀ a, M₀.U + H*Real.log M₀.modulus ≤ M₀.prefixDepth - M₀.d a) :
    ∃ B, ActsByBlocks B (P.localFlags hu v) ∧
      ∀ L : ScaledModel v κ, ∀ i,
        discount M₀ M₁ M₂ (P.localFlags hu v) L e (P.windfallAt R H v D Y t₀ u) i := by
  have hv := Archive.released v F D.Q Y P.loadAt M₀ R.Y hk sub hf
  refine ⟨_,P.basis_acts hu v,fun L i => ?_⟩
  subst t₀
  exact h.discount_for ha (hr L) (P.basis_acts hu v) hk hv i (hd i) hD (hw i) he

#print axioms portal
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
