import SpectralPortalLimit
import SelectedArchiveRegisterBudget

/-!
# Determinant and packet contacts in the realized portal gain
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open Haar (sample Division)
variable (t₀ : Index P.plan.process.grade → ℝ) (S : Finset ℕ)
local notation "q₀" => Row.ratio y j

variable (Z₀ : P.Rigged P.packetLog) (H₀ : ℕ) (w : ℕ)
local notation "Q₀" => (fun v : FinPlace E => DualPair.Q (r.paired v))
local notation "Y₀" => (fun v : FinPlace E => F.refineAt q₀ v w)

def totalWindfall :=
  ∑ v ∈ points E S, v.place.weight *
    P.windfallAt Z₀ H₀ v (r.paired v) (Y₀ v) t₀ (1 + Haar.tol w)

theorem scalar_contact_total :
    (∑ v ∈ points E S, v.place.weight * (Y₀ v).estimate (P.scalarAt v (Q₀ v))) =
      ∑ i, (frequencyProfile F S Q₀ Y₀ (P.residual i)).contact := by
  simp only [scalarAt,frequencyProfile,finitePair,Division.estimate,mul_sum]
  rw [sum_comm (γ:=P.plan.Out)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]

theorem windfall_total
    (hc : (∑ v ∈ points E S, v.place.weight * P.correctionAt Z₀ H₀ v) =
      P.archCharge Z₀ H₀) :
    P.totalWindfall t₀ S Z₀ H₀ w =
      (∑ v ∈ points E S, v.place.weight * P.localAmount v t₀ w) +
        (∑ i, (frequencyProfile F S Q₀ Y₀ (P.residual i)).contact) - P.archCharge Z₀ H₀ -
        ∑ i, (frequencyProfile F S Q₀ Y₀ (P.packet i)).contact := by
  rw [← P.scalar_contact_total S w,← hc,← P.contact_all S Q₀ Y₀,
    ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [windfallAt,P.windfall_eq (Y₀ v) Z₀ H₀ _ (F.refine_subset q₀ v w)]
  simp only [localAmount,Division.estimate,intake,mul_sub,sub_add_cancel]

theorem packet_products :
    ∑ i, (frequencyProfile F S Q₀ Y₀ (P.packet i)).product =
      ∑ i, P.packetMass i * P.packetLog i := by
  refine sum_congr rfl fun i _ => ?_
  change boardLength F (Function.curry (P.packet i)) * P.packetMass i /
    (Fintype.card Gal(E/ℚ):ℝ) = _
  rw [mul_comm, mul_div_assoc]
  rfl

theorem covered_correction :
    ∀ᶠ B : Finset ℕ in atTop, (∑ v ∈ points E (B.filter Nat.Prime),
      v.place.weight * P.correctionAt Z₀ H₀ v) = P.archCharge Z₀ H₀ := by
  filter_upwards [P.correct_all Z₀ H₀] with B hb
  have hp : points E (B.filter Nat.Prime) = points E B := by
    ext v
    simp only [mem_points,mem_filter,and_iff_left v.resPrime.prop]
  rwa [hp]

#print axioms windfall_total
#print axioms packet_products


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
