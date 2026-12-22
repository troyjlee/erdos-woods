import OrdersReserve
import OAI.NumberTheory.Beal.SpectralBound.CostBounds
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

/-!
# Reading the common part before mixed signals

An exchange is verified by a swap of the independent factors, two
deterministic recovery assertions and a bound for the cost of completing
the recovered information. The completion read may depend on the lab.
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
open SpectralBound
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {S E R V : Test K A}

abbrev Local (L : ScaledModel v κ) {X : Type} [Finite X] [Nonempty X] (A : Env X) :=
  Read L.series (fun _ => A)

def pairRead (L : ScaledModel v κ) (R V : Test K A) (e : X × X ≃ X × X) :
    Local L (A.prod A) :=
  (Read.prod (R.read L) (V.read L)).comap (fun _ => e)

theorem pull_price (e : X × X ≃ X × X) (he : (A.prod A).IsIso (A.prod A) e)
    (P Q : Local L A)
    (hp : P.right (fun _ => A) ≤ pairRead L R V e)
    (hq : (S.read L).left (fun _ => A) ≤ pairRead L R V e ⊔ Q.right (fun _ => A)) :
    (S.read L).cost + P.cost ≤ (R.read L).cost + (V.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => he)]
  exact Read.cost_decouple hp Q hq

theorem price_splice [L.WindowLaws] (e : X × X ≃ X × X) (he : (A.prod A).IsIso (A.prod A) e)
    (P Q : Local L A)
    (hp : P.right (fun _ => A) ≤ pairRead L R V e)
    (hq : (S.read L).left (fun _ => A) ≤ pairRead L R V e ⊔ Q.right (fun _ => A))
    {added saving : ℝ} (h : Afford (E.read L) P (added - saving)) :
    L.testPrice.cost S + L.testPrice.cost E + (saving - added) ≤
    L.testPrice.cost R + L.testPrice.cost V := by
  rw [show ∀ a b c : ℝ, a+b+(c-added) = a+b-(added-c) by intros; ring, sub_le_iff_le_add]
  rw [← Asymptotic.const_le (u:=L.U)]
  simp only [map_add,L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost h)
    _ ≤ _ := by rw [←add_assoc]; exact add_le_add (pull_price e he P Q hp hq) le_rfl

structure Splice (L : ScaledModel v κ) (S E R V : Test K A) (added saving : ℝ) where
  swap : X × X ≃ X × X
  iso : (A.prod A).IsIso (A.prod A) swap
  probe : Local L A
  extra : Local L A
  upgrade : Afford (E.read L) probe (added - saving)
  reserve : probe.right (fun _ => A) ≤ pairRead L R V swap
  signal : (S.read L).left (fun _ => A) ≤ pairRead L R V swap ⊔ extra.right (fun _ => A)

theorem Splice.price [L.WindowLaws] {added saving : ℝ} (h : Splice L S E R V added saving) :
    L.testPrice.cost S + L.testPrice.cost E + (saving - added) ≤
    L.testPrice.cost R + L.testPrice.cost V :=
  price_splice h.swap h.iso h.probe h.extra h.reserve h.signal h.upgrade

#print axioms Splice.price
end ErdosWoods.Comparison.Orders.Discount
