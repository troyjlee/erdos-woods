import OrdersGrouped
import OrdersAverages

/-!
# Apply the joint allowance to the filtered product formula and reserve
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open ErdosWoods.Comparison.Orders.Symmetric
variable {J X : Type} [Finite X] [Nonempty X] [Fintype J]
variable {A : Env X} {N : J → ℕ} {I : J → Type} [∀ j, Fintype (I j)] {q : ℚ} {r₀ : Radicals q K}

namespace Bench
variable (B : Bench r₀ A N I)
variable [IsGalois ℚ K] (P : System K) {payment : ℝ}

theorem priced (ha : Allowance P B.κ B.T payment) :
    (∑ v ∈ B.small, v.place.weight * (P.C.cost B.start - (P.W v B.κ).cost (B.flagged v))) +
    (∑ v ∈ B.remote, v.place.weight * (P.C.cost B.start - (P.W v B.κ).cost B.start)) ≤
    P.C.cost B.reduced - P.C.cost B.start + payment := by
  have hs := B.Y.routed (P₀:=pulses r₀ B.R N) (T:=B.T) (δ:=B.δ) (hk:=B.pos)
    B.nonneg (fun j => (B.R j).finite r₀ _) B.route
  have h : ∑ v ∈ B.small ∪ B.remote, v.place.weight *
      (P.C.cost B.start - (P.W v B.κ).cost (B.flagged v)) ≤
      P.C.cost B.reduced - P.C.cost B.start + payment := by
    refine substitute_allowance B.Y P B.T (weights B.R N) (pulses r₀ B.R N) (offsets B.R N)
      B.pos B.pure ha B.nonneg (fun j => (B.R j).finite r₀ _) B.gap hs ?_
    intro j τ
    have hj := B.all_active j
    change Schedule _ ((B.R j).flag (N j)) ((B.R j).poles r₀ (N j)) τ ((B.R j).gain (N j))
    by_cases hn : N j = 0
    · simp only [hn,ite_true] at hj
      rw [hn]
      exact (B.R j).scalar r₀ τ _ hj
    simp only [hn,ite_false] at hj
    exact (B.R j).schedule r₀ τ _ (Nat.pos_of_ne_zero hn) hj
  rw [Finset.sum_union B.separate] at h
  refine le_trans (le_of_eq (congrArg₂ (·+·) rfl ?_)) h
  exact Finset.sum_congr rfl fun v hv => by rw [B.idle hv]

namespace Reserve
variable {B} (H : Reserve B)

theorem priced_balance (hc : H.Checked) (ha : Allowance P B.κ B.T payment) (total : ℝ) :
    H.rebate total + H.common ≤ H.shortfall P.C total + H.growth P.C +
      H.increment P.C + (P.C.cost B.reduced - P.C.cost B.start) +
      (payment + B.κ * H.enlarged.fee) := by
  have hw : H.warm P.C ≤ P.C.cost B.reduced - P.C.cost B.start +
      (payment + B.κ * H.enlarged.fee) := by
    have hn := H.near P hc
    simp only [mul_add,Finset.sum_add_distrib] at hn
    rw [warm,Finset.sum_union B.separate]
    linarith only [hn,H.far P hc,B.priced P ha]
  rw [H.warm_eq _ total] at hw
  linarith only [hw]

#print axioms priced_balance
end Reserve
end Bench
end ErdosWoods.Comparison.Orders.Discount
