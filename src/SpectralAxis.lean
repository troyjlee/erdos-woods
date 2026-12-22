import SpectralIntervalSpacing

/-!
# Ordering a finite list of labelled bands on the signed axis

Only pieces with the same label are required to have disjoint interiors.
Adjacent pieces may share an endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix Filter OAI.NumberTheory.Beal
open scoped Topology Matrix ComplexConjugate
open Trace
namespace Axis
variable {D : Type} {u : D → Bool} {B : D → Band} {i j : D}

def left (n : Bool) (I : Band) := if n then -I.lo⁻¹ else I.hi⁻¹
def right (n : Bool) (I : Band) := if n then -I.hi⁻¹ else I.lo⁻¹

theorem width (n : Bool) (I : Band) : right n I - left n I = I.width := by
  cases n <;> simp [right,left,Band.width,one_div]
  ring

theorem lt (n : Bool) (I : Band) : left n I < right n I :=
  sub_pos.mp (by rw [width]; exact I.width_pos)

theorem neg_pos (I J : Band) : right true I < left false J :=
  (neg_neg_of_pos (inv_pos.mpr I.hi_pos)).trans (inv_pos.mpr J.hi_pos)

def Apart (u : D → Bool) (B : D → Band) :=
  ∀ i j, u i = u j → ∀ x : ℝ, x ∈ B i → x ∈ B j → i = j

namespace Apart
variable (h : Apart u B)
include h

theorem either (hij : i ≠ j) (he : u i = u j) :
    (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo := by
  by_contra! hn
  have hv := max_lt (B i).lt hn.1
  have hw := max_lt hn.2 (B j).lt
  exact hij (h i j he (max (B i).lo (B j).lo)
    ⟨le_max_left ..,hv⟩ ⟨le_max_right ..,hw⟩)

theorem ordered (hij : i ≠ j) :
    right (u i) (B i) ≤ left (u j) (B j) ∨ right (u j) (B j) ≤ left (u i) (B i) := by
  have hp {i j : D} (e : (B i).hi ≤ (B j).lo) :
      (B j).lo⁻¹ ≤ (B i).hi⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (B i).hi_pos e
  cases hi : u i <;> cases hj : u j
  · exact (h.either hij (hi.trans hj.symm)).symm.imp hp hp
  · exact Or.inr (neg_pos _ _).le
  · exact Or.inl (neg_pos _ _).le
  · exact (h.either hij (hi.trans hj.symm)).imp
      (fun e => neg_le_neg (hp e)) (fun e => neg_le_neg (hp e))

theorem injective : Function.Injective fun i => left (u i) (B i) := by
  intro i j he
  by_contra hn
  rcases h.ordered hn with e|e
  · exact ((lt _ _).trans_le e).ne he
  · exact ((lt _ _).trans_le e).ne he.symm

end Apart

abbrev order (h : Apart u B) : LinearOrder D :=
  LinearOrder.lift' (fun i => left (u i) (B i)) h.injective

def list (h : Apart u B) : @Intervals.Chain D (order h) :=
  letI := order h
  { a := fun i => left (u i) (B i)
    b := fun i => right (u i) (B i)
    pos := fun _ => lt _ _
    apart := by
      intro i j e
      have el : left (u i) (B i) < left (u j) (B j) := e
      exact (h.ordered e.ne).resolve_right ((el.trans (lt _ _)).not_ge) }

def signs (h : Apart u B) : @Intervals.Signs D (order h) :=
  letI := order h
  { neg := u
    first := by
      intro i j hi hj
      change left (u i) (B i) < left (u j) (B j)
      rw [hi,hj]
      exact (lt _ _).trans (neg_pos _ _) }

#print axioms list
end Axis
end ErdosWoods.Comparison.Orders.Cascade
