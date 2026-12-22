import OrdersReserve

/-!
# Averaged price terms in the global comparison

The depth reduction error and the reserve deficit are kept separate.
This allows the reserve extension to be controlled only on average
over prefix lengths. None of the displayed terms uses a warm price.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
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
variable {B : Bench r₀ A N I}
local notation "W₀" => ErdosWoods.Comparison.Orders.Window
namespace Reserve
variable (H : Reserve B)

/-- Net saving predicted by adding the shallow priors. -/
def rebate (total : ℝ) :=
  ∑ v ∈ B.small ∪ B.remote, v.place.weight * (H.depth v * total - H.cap v)

def shortfall (C : TestPrice K) (total : ℝ) :=
  ∑ v ∈ B.small ∪ B.remote, v.place.weight * H.depth v *
    (total + C.cost H.fixed + C.cost (H.baseTap v) - C.cost (H.baseTap v + H.prior))

def growth (C : TestPrice K) :=
  ∑ v ∈ B.small, v.place.weight * (H.added + C.cost H.archive - C.cost H.enlarged)

def common :=
  ∑ v ∈ B.small, v.place.weight * H.overlap v

/-- The mixed test takes both inputs. Its increment is over the cost of the
starting test and the independent reserve archive together. -/
def increment (C : TestPrice K) :=
  ∑ v ∈ B.small, v.place.weight *
    (C.cost (H.mixed v + H.prior) - C.cost B.start - C.cost H.archive)

def payment := B.κ * (B.T.fee + H.enlarged.fee)

theorem warm_eq (C : TestPrice K) (total : ℝ) :
    H.warm C =
      H.rebate total - H.shortfall C total +
      (H.common - H.growth C - H.increment C) := by
  unfold warm rebate shortfall common growth increment
  simp only [← Finset.sum_sub_distrib]
  refine congrArg₂ (·+·) (Finset.sum_congr rfl fun v _ => ?_) (Finset.sum_congr rfl fun v _ => ?_)
  · unfold saved
    ring
  · unfold exchangeTerm
    ring

theorem balance [IsGalois ℚ K] (P : System K) (checked : H.Checked) (total : ℝ) :
    H.rebate total + H.common ≤ H.shortfall P.C total + H.growth P.C +
      H.increment P.C + (P.C.cost B.reduced - P.C.cost B.start) + H.payment := by
  have h := H.compare P checked
  rw [H.warm_eq _ total,cold] at h
  unfold payment
  linarith only [h]

end Reserve
end Bench

structure Trial (K : Type) [Field K] [NumberField K] where
  q : ℚ
  root : Radicals q K
  J : Type
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  [blocks : Fintype J]
  A : Env X
  N : J → ℕ
  I : J → Type
  [cells : ∀ j, Fintype (I j)]
  bench : Bench root A N I
  reserve : Bench.Reserve bench
  checked : reserve.Checked
  total : ℝ
  factor : ℝ
  nonneg : 0 ≤ factor

namespace Trial
attribute [local instance] finite nonempty blocks cells
variable (U : Trial K)

def pure (C : TestPrice K) := C.cost U.bench.reduced - C.cost U.bench.start

def prior (C : TestPrice K) := U.reserve.shortfall C U.total

def paid := U.reserve.rebate U.total

variable {Λ : Type} (L : Finset Λ) (F : Λ → Trial K)

def avg (f : Trial K → ℝ) := ∑ i ∈ L, (F i).factor * f (F i)

theorem average [IsGalois ℚ K] (P : System K) :
    avg L F paid + avg L F (fun U => U.reserve.common) ≤
      avg L F (fun U => U.prior P.C) + avg L F (fun U => U.reserve.growth P.C) +
      avg L F (fun U => U.reserve.increment P.C) + avg L F (fun U => U.pure P.C) +
      avg L F (fun U => U.reserve.payment) := by
  unfold avg
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [mul_add,paid,prior,pure] using mul_le_mul_of_nonneg_left
    ((F i).reserve.balance P (F i).checked (F i).total) (F i).nonneg

end Trial
#print axioms Trial.average
end ErdosWoods.Comparison.Orders.Discount
