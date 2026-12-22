import OrdersCircuitProjection

/-!
# Supplying the literal output from its leaves at a common height

Each finite assignment has a finite range. For a single gate it is
therefore enough to use one reduction of the integral output that
separates this range, even if it differs from every other gate.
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

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {H : ℝ}

omit [Nonempty X] in
theorem at_fragment {a : Angle} {f y : X → 𝓞 K} (hh : t ≤ H) (ht : 0 ≤ t)
    (hw : W.Assigns (fun _ => A) w) (tf : A.Typed a.all f) (ty : A.Typed a.mid y)
    (h : W.HasTapMod (Jets.output a) H 0 (fun i u => y (w i u) - f (w i u)))
    (hf : W.At (up t) (fun i u => f (w i u))) :
    W.At (up t) (fun i u => y (w i u)) := by
  obtain ⟨n,hn,hj⟩ := ((eventually_gt_atTop (0:ℕ)).and (SectorTap.eventually_injOn_modO
    (Set.finite_range y))).exists
  let : NeZero n := ⟨hn.ne'⟩
  have d := h.neg.send_exact (fun _ => (modO (K:=K) n).toAddMonoidHom)
  have e : Digit.Seen W a H
      ((fun i u => modO n (f (w i u))) - (fun i u => modO n (y (w i u)))) := by
    apply d.congr
    exact Eventually.of_forall fun i => funext fun u => by simp [map_sub]
  have hx := hw.typed (Eventually.of_forall fun _ => tf)
  have hy := hw.typed (Eventually.of_forall fun _ => ty)
  have h₁ := Batch.Walk.at_output (a:=a) (G:=_) (H:=H-t) (c:=t)
    (sub_nonneg.mpr hh) ht (hx.map (fun _ => modO n)) (hy.map (fun _ => modO n))
    (by rw [sub_add_cancel]; exact e) (hf.map (fun _ => modO n))
  exact h₁.of_factors (Eventually.of_forall fun _ _ _ he =>
    hj (Set.mem_range_self _) (Set.mem_range_self _) he)

theorem through (C : Circuit K b A q) (ht : 0 ≤ t) (hh : t ≤ H)
    (hw : W.Sees ((C.background H).read L) w)
    (start : ∀ j i, W.At (up t) (fun k y => C.terminal j i (w k y))) :
    ∀ i, W.At (up t) (fun k y => C.out i (w k y)) := by
  induction C with
  | leaf => exact start ()
  | @fork a ha l r q₁ q₂ x y z tz m il ir =>
    have h := hw.assigns
    rw [background,Test.read_add,Test.read_add,Test.read_add,Test.read_sum,World.sees_sup,
      World.sees_sup,World.sees_sup,World.sees_finset_sup] at hw
    intro i
    let f (u : X) := ∑ j : b × b, m i j.1 j.2 * x.out j.1 u * y.out j.2 u
    have hf : A.Typed a.all f := by
      intro v z hv
      exact Finset.sum_congr rfl fun j _ => by
        rw [(x.typed j.1).mono a.left_le hv,(y.typed j.2).mono a.right_le hv]
    have hd := hw.2.2 i (Finset.mem_univ i)
    rw [Test.read_tap,Tap.sees_read] at hd
    refine at_fragment hh ht h hf (tz i) hd.2 ?_
    have h₁ := il hw.1.1.1 (fun j => start (.inl j))
    have h₂ := ir hw.1.1.2 (fun j => start (.inr j))
    have he := World.at_sum (d:=Finset.univ) fun (j : b × b) _ =>
      (h₁ j.1).map₂ (h₂ j.2) (fun _ x y => m i j.1 j.2 * x * y)
    convert he using 1
    funext k u
    simp [f]

theorem upper (C : Circuit K b A q) (ht : 0 ≤ t) (hh : t ≤ H)
    (hw : W.Sees ((C.background H).read L) w)
    (start : ∀ j i, W.At (up t) (fun k y => C.terminal j i (w k y))) :
    W.Sees ((C.literal t).read L) w := by
  rw [literal,Test.read_sum,World.sees_finset_sup]
  refine ⟨hw.assigns,fun i _ => ?_⟩
  rw [Test.read_tap,Tap.sees_read]
  exact ⟨hw.assigns,World.hasTapMod_of_at (hw.assigns.typed
    (Eventually.of_forall fun _ => C.typed i)) (hw.assigns.zero.map _)
    (C.through ht hh hw start i) (by simp)⟩

#print axioms upper
end Circuit
end ErdosWoods.Comparison.Orders.Tree
