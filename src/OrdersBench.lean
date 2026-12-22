import OrdersIndependent
import OrdersLeading

/-!
# The product-formula comparison for a filtered experiment

The fixed places have actual row bases and shifts. The remote places are
added to recover old-band contributions. At those places the flag basis
is the identity and the shifted signal is exactly the initial test.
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

omit [Finite X] [Nonempty X] [∀ j, Fintype (I j)] in
theorem Family.idle (Y : Family K A (fun j => Rows (N j))) (R : ∀ j, Sheet K (I j))
    (h : ∀ j, (R j).basis v = 1 ∧ (R j).shift v = 0) :
    Y.localTest (weights R N v) = Y.direct 0 := by
  unfold localTest direct
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have he : Y.basisArg j (weights R N v j) k = Y.exactArg j k := by
    unfold basisArg exactArg
    simp only [weights,Sheet.flag,(h j).1,rho_one]
    congr 1
    funext x
    simp [Matrix.one_apply]
  rw [he]
  simp [weights,Sheet.flag,(h j).2]

structure Bench (r₀ : Radicals q K) (A : Env X) (N : J → ℕ) (I : J → Type)
    [∀ j, Fintype (I j)] where
  small : Finset (FinPlace K)
  remote : Finset (FinPlace K)
  separate : Disjoint small remote
  κ : ℝ
  pos : 0 < κ
  Y : Family K A (fun j => Rows (N j))
  R : ∀ j, Sheet K (I j)
  active : Active N R small
  quiet : ∀ v ∈ remote, ∀ j, (R j).basis v = 1 ∧ (R j).shift v = 0
  nonneg : ∀ j, 0 ≤ Y.depth j
  T : Test K A
  pure : T.Pure
  δ : ℝ
  gap : 0 < δ
  route : ∀ j, ∀ p ∈ (R j).poles r₀ (N j), 0 < p.order → Y.Routed T pos δ p

namespace Bench
variable (B : Bench r₀ A N I)

def start := B.T + B.Y.direct 0

def reduced := B.T + B.Y.direct (offsets B.R N)

def flagged (v : FinPlace K) := B.T + B.Y.localTest (weights B.R N v)

theorem idle (hv : v ∈ B.remote) : B.flagged v = B.start := by
  rw [flagged,B.Y.idle B.R (B.quiet _ hv)]
  rfl

omit [Fintype J] in
theorem all_active : Active N B.R (B.small ∪ B.remote) := by
  intro j
  have hj := B.active j
  split <;> rename_i he <;> simp only [he,ite_true,ite_false] at hj
  · intro v hv
    exact (Finset.mem_union.mp hv).elim (hj v) (fun h => B.quiet _ h j)
  obtain ⟨hm,d,hd,h⟩ := hj
  refine ⟨hm,d,hd,fun x hx => ?_⟩
  rw [Sheet.margin,Finset.sum_union B.separate,
    Finset.sum_eq_zero (s:=B.remote) (fun v hv => by simp [(B.quiet v hv j).2]), add_zero]
  exact h x hx

variable [IsGalois ℚ K] (P : System K)

theorem pf :
    (∑ v ∈ B.small, v.place.weight * (P.C.cost B.start - (P.W v B.κ).cost (B.flagged v))) +
    (∑ v ∈ B.remote, v.place.weight * (P.C.cost B.start - (P.W v B.κ).cost B.start)) ≤
    P.C.cost B.reduced - P.C.cost B.start + B.κ*B.T.fee := by
  have hs := B.Y.routed (P₀:=pulses r₀ B.R N) (T:=B.T) (δ:=B.δ) (hk:=B.pos)
    B.nonneg (fun j => (B.R j).finite r₀ _) B.route
  have h : ∑ v ∈ B.small ∪ B.remote, v.place.weight *
      (P.C.cost B.start - (P.W v B.κ).cost (B.flagged v)) ≤
      P.C.cost B.reduced - P.C.cost B.start + B.κ*B.T.fee := by
    refine substitute B.Y P B.T (weights B.R N) (pulses r₀ B.R N) (offsets B.R N)
      B.pos B.pure B.nonneg (fun j => (B.R j).finite r₀ _) B.gap hs ?_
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

end Bench
#print axioms Bench.pf
end ErdosWoods.Comparison.Orders.Discount
