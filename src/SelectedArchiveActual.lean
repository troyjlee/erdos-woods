import SelectedArchiveStamp
import SpectralBoardStages
import SpectralArchCharge

/-! # Lift the actual field matrices to each finite comparison -/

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

def stamp (H : ℕ) (x : Board E F) := Jet.multiple (P.augmented R x) H

def correctionAt (R : P.Rigged b) (H : ℕ) (v : FinPlace E) :=
  Archive.charge v F (P.stamp R H)

def threads (v : FinPlace E) (Q : Prism v.resPrime E) {cuts : Finset ℝ}
    (Y : Haar.Division (Haar.base v.resPrime) cuts) :=
  Archive.channels v F Q Y P.loadAt

theorem lift_one (hΩ : Ω ∈ Y.parts) {a : 𝓞 E}
    (ha : ∀ x, Nonempty ((P.augmented R x).Integral 1 a R.Y)) :
    ∃ W : Jet.Stage.FieldLifts P.Dimensions (P.stages L₀ b₀) (Archive.slots v F Ω)
        (P.overField R) ((P.threads v D.Q Y).orderAt Ω),
      Nonempty (W.Integral 1 a R.Y) ∧
        ∀ H, W.loss H = Archive.scalarLoss v F (P.stamp R H) Ω := by
  refine Archive.carriage v F D.Q Y P.loadAt (P.augmented R) (P.stages L₀ b₀)
    hΩ ha ?_ ?_
  · exact fun g _ _ hi => P.stages_vector L₀ b₀ g (one_sample v Y hΩ) hi
  · exact fun g _ _ hi k _ => (P.stages_matrix L₀ b₀ g hi k.1).symm

theorem correct_all (H : ℕ) :
    ∀ᶠ S : Finset ℕ in atTop,
      (∑ v ∈ points E S, v.place.weight * P.correctionAt R H v) = P.archCharge R H :=
  Archive.charge_all F (P.stamp R H)

theorem correct_sample (H : ℕ) (sub : F.panelCuts v.resPrime ⊆ cuts) :
    (∑ Ω ∈ Y.parts, Ω.width * Archive.scalarLoss v F (P.stamp R H) Ω) =
      P.correctionAt R H v :=
  Archive.loss_exact v F Y (P.stamp R H) sub

#print axioms lift_one
#print axioms correct_all
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
