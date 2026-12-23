import Three.Rule.UpperRule

/-!
# Membership in the dual polynomial spaces

A join of expressions is interpreted by an intersection. The two
meets in the rule give a sum of three polynomial spaces, each cut
off separately at degree L.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}


abbrev Cut (p : ℕ) [Fact p.Prime] (L : ℝ) := w722469 p depth (Closed p) L

abbrev piece (p : ℕ) [Fact p.Prime] (L : ℝ) (a : Data N) (q : ℕ) (t : ℤ) :=
  w949381.w465421 p depth L (sites a q t)

variable {a : Data N} {F : Cut p L}

theorem join_list {w : Label} {ws : List Label} {T : Finset Axis} {c : ℝ}
    (h : ∀ v ∈ w :: ws, F ∈ piece p L a q t (.atom (.t v T c))) :
    F ∈ piece p L a q t (w213154 w ws T c) := by
  induction ws with
  | nil => exact h w (by simp)
  | cons v vs ih =>
    refine ⟨h v (by simp),ih ?_⟩
    intro u hu
    exact h u (by simp only [List.mem_cons] at *;tauto)

theorem grid_part (a : Data N) (q : ℕ) (t : ℤ) (hl : 0 < L)
    (h : Above (filters p a).grid (22*e*L*p) (F.val : RingAt (Closed p))) :
    F ∈ piece p L a q t each := by
  have he := e_pos
  have hg := (grid_vanish (P:=F.val) (sampled p a) (L:=22*e*L) (by positivity)).mp h
  apply join_list
  intro v hv
  obtain ⟨j,rfl⟩ := (mem_nodes v).mp hv
  exact hg j

theorem zero_part {c : ℝ} {T : Finset Axis} (a : Data N) (q : ℕ) (t : ℤ) (hc : 0 ≤ c*L)
    (h : Above (translated T (0:Point p (Closed p))) (c*L*p) (F.val : RingAt (Closed p))) :
    F ∈ piece p L a q t (.atom (.t .orig T c)) := by
  change F.val ∈ w084218 depth (Closed p) (w664217 p (Closed p) (0:Axis → ℤ)) (w502878 T) (c*L)
  rw [origin_point]
  exact (vanish (P:=F.val) _ _ hc).mp h

theorem height_part (a : Data N) (q : ℕ) (t : ℤ) (hl : 0 < L)
    (h : Below (cost (Closed p) (tau p)) (gamma*L*p*38500000) (F.val : RingAt (Closed p))) :
    F ∈ piece p L a q t degree := by
  have hg : 0 < gamma := by unfold gamma e;norm_num
  exact (Bridge.weighted (P:=F.val) (mul_pos hg hl)).mp h

theorem sum_part (A B C : Cut p L)
    (ha : A ∈ piece p L a q t each)
    (hb : B = 0)
    (hc : C ∈ piece p L a q t atOrigin)
    (hd : A+B+C ∈ piece p L a q t degree) :
    A+B+C ∈ piece p L a q t main := by
  have hab : A+B ∈ piece p L a q t combined := by rw [hb,add_zero];exact ha
  exact ⟨Submodule.add_mem_sup hab hc,hd⟩

theorem admit (q : ℕ) (t : ℤ) (hl : 0 < L) {U : RingAt (Closed p)}
    (h : Admitted p L (filters p a) (cost (Closed p) (tau p)) U) :
    ∃ u : U ∈ Cut p L, (⟨U,u⟩ : Cut p L) ∈ piece p L a q t main := by
  obtain ⟨hu,hw,A,B,C,rfl,ha,hb,hc,oa,ob,oc⟩ := h
  have he := e_pos
  have hg := price_pos
  let A' : Cut p L := ⟨A,(Bridge.ordinary hl).mp ha⟩
  let B' : Cut p L := ⟨B,(Bridge.ordinary hl).mp hb⟩
  let C' : Cut p L := ⟨C,(Bridge.ordinary hl).mp hc⟩
  refine ⟨(Bridge.ordinary hl).mp hu,sum_part A' B' C' ?_ ?_ ?_ ?_⟩
  · exact grid_part a q t hl oa
  · obtain ⟨j,hj,ht⟩ := ob
    have hjp : 0 < j := by exact_mod_cast (lt_of_le_of_lt (show (0:ℝ) ≤ _ by positivity) ht)
    exact Subtype.ext (hj.resolve_left hjp.ne')
  · exact zero_part (c:=price+6*e) (T:=flagSet) a q t (by positivity) oc
  exact height_part a q t hl hw

#print axioms admit
end ErdosWoods.Three.Rule
