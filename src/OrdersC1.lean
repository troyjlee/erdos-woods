import OrdersTreeSupply

/-!
# Jet supply from actual marked leaves

The cost system uses genuine undenominated windows on the enlarged
dyadic bands. Both multiplicity and required terminal depth come
directly from the finite tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

namespace Circuit

variable (C : Circuit K b A q) (M : s.Leaf → Bool) {ε : ℝ}

omit [NumberField K] [Finite X] [Nonempty X] in
theorem record_le (i : s.Leaf) :
    record _ (C.terminal_typed i) ≤ C.background t := by
  induction C with
  | leaf _ _ => exact le_rfl
  | @fork a ha l r L R x y z tz m X Y =>
    rcases (show l.Leaf ⊕ r.Leaf from i) with j|j
    · exact le_trans (X j) (le_trans (le_trans le_self_add le_self_add) le_self_add)
    · exact le_trans (Y j) (le_trans (le_trans le_add_self le_self_add) le_self_add)

def markerBand (D : Band) (i : s.Leaf) (he : 0 ≤ ε) : Band :=
  pad (D.scale (s.share i) (by unfold Shape.share; positivity)) ε he

omit [Finite X] [Nonempty X] in
theorem marker_len (i : s.Leaf) (he : 0 ≤ ε) :
    (markerBand D i he).len = D.len + 2*ε := by
  rw [markerBand,pad_len,Band.len_scale]

def markers (τ : Gal(K/ℚ)) (D : Band) (he : 0 ≤ ε) (t : ℝ) : Test K A :=
  ∑ i, if M i then ∑ k, Jet.leaf τ (C.terminal_typed i k) (markerBand D i he) t else 0

omit [Finite X] [Nonempty X] in
theorem marker_le {i : s.Leaf} (hi : M i) (k : b) (he : 0 ≤ ε) :
    Jet.leaf τ (C.terminal_typed i k) (markerBand D i he) t ≤ C.markers M τ D he t := by
  let f (i : s.Leaf) : Test K A :=
    if M i then ∑ k, Jet.leaf τ (C.terminal_typed i k) (markerBand D i he) t else 0
  refine le_trans ?_ (Finset.single_le_sum (f:=f) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [show f i = _ from ite_eq_left hi]
  exact Finset.single_le_sum
    (f:=fun k => Jet.leaf τ (C.terminal_typed i k) (markerBand D i he) t)
    (fun _ _ => zero_le) (Finset.mem_univ k)

/-- Theorem C, jet supply on any elementary slot of one packet.
The same conclusion holds when other tests are added to the context. -/
theorem supply (h : Pitch η) (he : 0 ≤ ε) (hk : 0 < κ)
    (hp : 2*s.height*η ≤ ε) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hb : C.background t ≤ S) (hm : C.markers M τ D he t ≤ S) (k : b) :
    C.out k ∈ deliveries S I κ τ D (∑ i, (M i).toNat) u := by
  apply C.sum_delivery h hk hb hu ht
  intro i j
  cases hi : M i with
  | false =>
    exact zero_delivery (record_read (tf:=C.terminal_typed i) ((C.record_le i).trans hb) j)
  | true =>
    have hle : h.path D (s.depth i) ≤ markerBand D i he :=
      h.path_sub _ _ he <| le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.depth_le i)) (by norm_num)) h.pos.le) hp
    have htest := (C.marker_le M (τ:=τ) (D:=D) (t:=t) hi j he).trans hm
    obtain ⟨R,rfl⟩ := exists_add_of_le htest
    exact delivery_left (delivery_le hle le_rfl (delivery_leaf (C.terminal_typed i j)))

#print axioms supply
end Circuit
end ErdosWoods.Comparison.Orders.Tree
