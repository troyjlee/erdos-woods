import OrdersBacklink

/-!
# Temperatures at intermediate nodes

In addition to the specified temperature, each signal is available at
the floor. This permits negative values in the affine temperature formulas.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {I : Sector} {a : Angle} {s t H C J γ β : ℝ}

abbrev Signal (W : World L) (D : Type) := W.Val (fun _ => D)

structure Warm {D : Type} (W : World L) (I : Sector) (t : ℝ) (x : Signal W D) : Prop where
  typed : W.Typed I x
  floor : W.At 0 x
  high : W.At (up t) x

namespace Warm

variable {D E : Type} {x y : Signal W D}

theorem const (d : D) : Warm W I t (fun _ _ => d) :=
  ⟨W.typed_const _ (fun _ => d),W.at_const _ (fun _ => d),W.at_const _ (fun _ => d)⟩

theorem cool (h : Warm W I t x) (le : s ≤ t) : Warm W I s x :=
  ⟨h.typed,h.floor,h.high.cool (by simpa using le)⟩

theorem map (h : Warm W I t x) (f : D → E) : Warm W I t (fun i w => f (x i w)) :=
  ⟨h.typed.map (fun _ => f),h.floor.map (fun _ => f),h.high.map (fun _ => f)⟩

theorem recover (f : D → E) (inj : Function.Injective f)
    (h : Warm W I t (fun i w => f (x i w))) : Warm W I t x :=
  ⟨h.typed.of_factors (Eventually.of_forall fun _ _ _ he => inj he),
    h.floor.of_factors (Eventually.of_forall fun _ _ _ he => inj he),
    h.high.of_factors (Eventually.of_forall fun _ _ _ he => inj he)⟩

theorem add [Add D] (h : Warm W I t x) (k : Warm W I t y) : Warm W I t (x+y) :=
  ⟨h.typed.add k.typed,h.floor.add k.floor,h.high.add k.high⟩

theorem sub [Sub D] (h : Warm W I t x) (k : Warm W I t y) : Warm W I t (x-y) :=
  ⟨h.typed.sub k.typed,h.floor.sub k.floor,h.high.sub k.high⟩

theorem sum [AddCommMonoid D] {α : Type} {T : α → Signal W D} {A : Finset α}
    (h : ∀ i ∈ A, Warm W I t (T i)) : Warm W I t (∑ i ∈ A, T i) :=
  ⟨World.typed_sum fun i hi => (h i hi).typed,
    World.at_sum fun i hi => (h i hi).floor,World.at_sum fun i hi => (h i hi).high⟩

theorem side {b : Bool} (h : Warm W (a.side b) (s+γ) x) (hγ : 2*a.η*s ≤ γ) :
    Width.Side W a b (max s 0) x := by
  refine ⟨le_max_right _ _,h.typed,?_⟩
  rcases le_total s 0 with hs|hs
  · rw [max_eq_right hs,Width.widen_zero,up_zero]; exact h.floor
  · rw [max_eq_left hs]
    exact h.high.cool (by simp; unfold Width.widen; linarith)

theorem combine {G : Type} [AddCommGroup G] [Finite G] {y : Signal W E}
    (hx : Warm W a.left (s+γ) x) (hy : Warm W a.right (t+γ) y)
    (hl : 2*a.η*s ≤ γ) (hr : 2*a.η*t ≤ γ) (hh : 2*H ≤ s+t) (f : D → E → G) :
    W.Has (Probe.mask (I:=a.all) a.mid 0 (up H)) (fun i w => f (x i w) (y i w)) := by
  exact (side (b:=false) hx hl).combine (side (b:=true) hy hr)
    (hh.trans (add_le_add (le_max_left _ _) (le_max_left _ _))) (fun _ => f)

#print axioms combine
end Warm
end ErdosWoods.Comparison.Orders.Tree
