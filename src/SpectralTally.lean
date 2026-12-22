import SpectralTotal
import SpectralGap
import SelectedNullLimits

/-!
# Summing the two local price components with the actual weights
-/

set_option autoImplicit false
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
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}


def flagsPaid (B : Finset ℕ) := ∑ v ∈ points E B, v.place.weight * r.flagLog B v

theorem primary_sum (hB : Prices.Covers s B) (hb : (∑ b, r.markHeight s b) = r.archCost s +
    (∑ v ∈ points E B, v.place.weight * r.finitePart v s)) :
    (∑ v ∈ points E B, v.place.weight * r.primaryLimit v s) =
      r.lifts.degree * (r.gap s B + Infinity.total s + r.flagsPaid B + r.archCost s +
        localDifferent E B / 4 * squareMass s) := by
  rw [gap,hb,← Prices.total hB,← weight_sum E hB.only]
  rw [show ∑ v ∈ points E B, v.place.weight * r.primaryLimit v s =
    r.lifts.degree * ((∑ v ∈ points E B, v.place.weight *
        (r.volumeLog s (Local.reading j (Row.ratio y j)) v - r.flagLog B v)) +
       r.flagsPaid B - (∑ v ∈ points E B, v.place.weight * r.finitePart v s) -
       (∑ v ∈ points E B, v.place.weight * (Prices.fee s v.resPrime.val * log v.resPrime.val)) +
       localDifferent E B / 4 * squareMass s) by
    rw [flagsPaid,localDifferent,sum_div,sum_mul,← sum_add_distrib,
      ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun v _ => by unfold primaryLimit; ring]
  ring

def gridShift (B : Finset ℕ) (L H N : ℕ) (f : ℕ → ℝ) :=
  ∑ v ∈ points E B, v.place.weight * (Fintype.card Gal(E/ℚ) *
    (flagRate (Row.ratio y j) v.resPrime.val / 2) * Null.length (L*H*N) f)

omit [IsGalois ℚ E] in
theorem grid_trace_sum (pr : ∀ p ∈ B, Nat.Prime p)
    (hb : totalOn A (fun x => t x.2 * Settings.detTerm r A x) =
      ∑ v ∈ points E B, v.place.weight * r.detTotal v A t) :
    (∑ v ∈ points E B, v.place.weight * r.gridTraceLimit v A t L H N f) =
      Fintype.card Gal(E/ℚ) * (localDifferent E B / 2 * Null.squares L H N f +
        ∑ p ∈ B, Null.localContact L H N A.last p f) +
      totalOn A (fun x => t x.2 * Settings.detTerm r A x) +
      gridShift (E:=E) (y:=y) (j:=j) B L H N f := by
  rw [hb,← weight_sum E pr,localDifferent,gridShift,sum_div,sum_mul,
    ← sum_add_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun v _ => by unfold gridTraceLimit; ring

#print axioms primary_sum
#print axioms grid_trace_sum
end ErdosWoods.Comparison.Orders.Radicals
