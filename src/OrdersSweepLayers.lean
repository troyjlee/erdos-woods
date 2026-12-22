import OrdersSweepBands

/-!
# Additivity across different rates of one jet

Specifying a list of strips, one per layer, costs at least the sum
of their areas. There is no requirement that the heights be ordered.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]


theorem layer_cap (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (f : Fin j → Strip b)
    (U : BProbe L I T.X) (hu : ∀ i : Fin j, T.jet I s (i.val+1) (f i) ≤ U) :
    ∑ i, (f i).area ≤ U.cap := by
  induction j generalizing U with
  | zero => simpa using cap_nonneg U
  | succ j ih =>
    rw [Fin.sum_univ_succ,← T.C.cap_add (P.eta s),add_comm (T.C.star _ _).cap]
    refine add_le_add ?_ (ih (by omega) (fun i => f i.succ) _ ?_)
    · rw [← T.cap_one I hs]
      exact cap_mono (T.C.le_ker.mpr ⟨hu 0,T.kill_one I hs _⟩)
    · intro i
      rw [← Jet.lower T I s (by omega : i.val+1 < b.n)]
      exact T.C.star_mono _ (hu i.succ)

def layers (s : Jets.Slot p K) (f : Fin j → Strip b) :=
  univ.sup fun i => T.jet I s (i.val+1) (f i)

theorem layers_cost (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (f : Fin j → Strip b) :
    ∑ i, (f i).area ≤ (layers T I s f).cap :=
  layer_cap T I hs hj f _ fun i =>
    le_sup (f:=fun i : Fin j => T.jet I s (i.val+1) (f i)) (mem_univ i)

#print axioms layers_cost
end ErdosWoods.Comparison.Orders.Tree.Sweep
