import OrdersSubstitution
import OrdersWindows
import OrdersSheetWeight

/-!
# Independent-orders comparison for trace-column sheets

Every block may use its own finite set of cells, orders, scalar offsets
and degree. The hypotheses concern integral input data, direct supply
of the specified rows at large primes and two laboratory inequalities.
The argument produces the price comparison itself using a single system
for all the tests.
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
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
open Jets
variable {t₀ : ℚ} (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ))
variable [IsGalois ℚ K] {J X : Type} [Finite X] [Nonempty X] [Fintype J]
variable {A : Env X} {N : J → ℕ} {I : J → Type} [∀ j, Fintype (I j)]
variable (R : ∀ j, Sheet K (I j)) (Y : Family K A (fun j => Rows (N j)))

def pulses (r₀ : Radicals t₀ K) (R : ∀ j, Sheet K (I j)) (N : J → ℕ) :=
  fun j => (R j).poles r₀ (N j)

def weights (R : ∀ j, Sheet K (I j)) (N : J → ℕ) :=
  fun v j => (R j).flag (N j) v

def offsets (R : ∀ j, Sheet K (I j)) (N : J → ℕ) :=
  fun j => (R j).gain (N j)

def Active (N : J → ℕ) (R : ∀ j, Sheet K (I j)) (S : Finset (FinPlace K)) : Prop :=
  ∀ j, if N j = 0 then (R j).Plain S else (R j).Useful S

theorem independent (b : ErdosWoods.Comparison.Orders.Window K A) (P : WindowPrice.System K)
    (T : Test K A) (ht : T.Pure) (ha : Active N R b.places) (ht' : ∀ j, 0 ≤ Y.depth j)
    {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ v in cofinite, Y.Supply T b.pos (pulses r₀ R N) δ v)
    (cap gain : FinPlace K → ℝ)
    (lab : b.Readings (fun v => T + Y.localTest (weights R N v)) cap gain) :
    (∑ v ∈ b.places, v.place.weight * b.net P.C
      (fun _ => P.C.cost (T + Y.direct 0)) cap gain v) ≤
      P.C.cost (T + Y.direct (offsets R N)) - P.C.cost (T + Y.direct 0) +
        b.κ * (T.fee + b.enlarged.fee) := by
  rw [mul_add,←add_assoc]
  refine b.compare P _ _ _ _ _ lab (substitute Y P T _ _ _ b.pos ht ht'
    (fun j => (R j).finite r₀ _) hδ hs ?_)
  intro j τ
  have hj := ha j
  change Schedule b.places ((R j).flag (N j)) ((R j).poles r₀ (N j)) τ ((R j).gain (N j))
  by_cases hn : N j = 0
  · simp only [hn,ite_true] at hj
    rw [hn]
    exact (R j).scalar r₀ τ b.places hj
  simp only [hn,ite_false] at hj
  exact (R j).schedule r₀ τ b.places (Nat.pos_of_ne_zero hn) hj

#print axioms independent
end ErdosWoods.Comparison.Orders.Discount
