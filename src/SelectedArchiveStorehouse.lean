import SelectedArchiveThrough
import SelectedArchivePattern

/-! # The prefix suffices for every smaller marked level in a trial -/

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

def stocked : Prop :=
  ∀ x : Board E F, ∀ j i, ∀ l ≤ P.loadAt x i, M₀.original R.Y j i ∈
    deliveries (revenue M₀) M₀.cut.J κ x.1⁻¹ (x.2.val.scale κ hk) l M₀.prefixDepth

theorem stock_prefix (h : P.stocked R M₀ hk) : P.supplies R M₀ hk :=
  fun x j i => h x j i _ le_rfl

theorem stock_direct (h : P.stocked R M₀ hk)
    (hd : ∀ j, M₀.d j + M₀.U ≤ M₀.prefixDepth)
    (x : Board E F) : M₀.Served R.Y hk x.1⁻¹ x.2.val (P.loadAt x) := by
  intro j i l hl
  have he : M₀.T = revenue M₀ + differences M₀ := by
    rw [machine_T,revenue]; ac_rfl
  rw [he]
  exact delivery_left (delivery_le le_rfl (hd j) (h x j i l hl))

#print axioms stock_direct
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
