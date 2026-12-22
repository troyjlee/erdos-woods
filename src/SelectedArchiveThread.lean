import SelectedArchiveActual
import SpectralBundle

/-! # Identify the portal contact bill with the original packet cost -/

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

def packetContact (v : FinPlace E) (Q : Prism v.resPrime E) (u : ℝ) :=
    ∑ i, Symmetric.interaction Q (enumerate v F (Function.curry (P.packet i)) u)

theorem thread_fee (Q : Prism v.resPrime E) [LinearOrder (Jets.Slot v.resPrime E)]
    (B : Band) : (P.threads v Q Y).fee B = P.packetContact v Q (sample B) := by
  rw [threads,Archive.channels,Jet.Channels.booked_fee]
  rw [Fintype.sum_sum_type,packetContact]
  have hz (k : P.ColumnsOf ⊕ P.ColumnsOf) :
      Archive.labels v F P.loadAt B (.inr k) = [] := by
    simp [Archive.labels,loadAt,padded,enumerate]
  simp only [hz,Symmetric.interaction_nil,sum_const_zero,add_zero]
  rfl

theorem contact_all (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)) :
    (∑ v ∈ points E S, v.place.weight * (Y v).estimate (P.packetContact v (Q v))) =
      ∑ i, (frequencyProfile F S Q Y (P.packet i)).contact := by
  simp only [packetContact,frequencyProfile,finitePair,Haar.Division.estimate,mul_sum]
  rw [sum_comm (γ:=P.plan.In)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]

#print axioms thread_fee
#print axioms contact_all
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
