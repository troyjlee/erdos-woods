import SelectedArchiveThread

/-! # Unnormalized local gain and the cancellation of all finite determinant terms -/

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

def windfall (H : ℕ) (v : FinPlace E) (Q : Prism v.resPrime E) {cuts : Finset ℝ}
    (Y : Haar.Division (Haar.base v.resPrime) cuts) (U : Band → ℝ) :=
  ∑ Ω ∈ Y.parts, Ω.width * (U Ω - Archive.scalarLoss v F (P.stamp R H) Ω -
    P.packetContact v Q (sample Ω))

theorem windfall_eq (H : ℕ) (Q : Prism v.resPrime E)
    (sub : F.panelCuts v.resPrime ⊆ cuts) (U : Band → ℝ) :
    P.windfall R H v Q Y U =
      (∑ Ω ∈ Y.parts, Ω.width * U Ω) - P.correctionAt R H v -
        Y.estimate (P.packetContact v Q) := by
  simp only [windfall,mul_sub,sum_sub_distrib,P.correct_sample Y R H sub]
  rfl

theorem windfall_all (H : ℕ) :
    ∀ᶠ S : Finset ℕ in atTop,
    ∀ (Q : ∀ v : FinPlace E, Prism v.resPrime E) {cuts : FinPlace E → Finset ℝ}
      (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)),
      (∀ v ∈ points E S, F.panelCuts v.resPrime ⊆ cuts v) →
      ∀ U : FinPlace E → Band → ℝ,
      (∑ v ∈ points E S, v.place.weight * P.windfall R H v (Q v) (Y v) (U v)) =
        (∑ v ∈ points E S, v.place.weight * ∑ Ω ∈ (Y v).parts, Ω.width * U v Ω) -
        P.archCharge R H - ∑ i, (frequencyProfile F S Q Y (P.packet i)).contact := by

  filter_upwards [P.correct_all R H] with S hs
  intro Q c Y sub U
  rw [←hs,← P.contact_all S Q Y,←sum_sub_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun v hv => by
    rw [P.windfall_eq (Y v) R H (Q v) (sub v hv),mul_sub,mul_sub]

#print axioms windfall_all
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
