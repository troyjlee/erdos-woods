import SpectralDesign

/-!
# Realizing the auxiliary order lists of the clipping mesh
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}
variable {Y : Type} {K Z : ℕ} {S : Schedule X G I m}
  {P : Extension X Y (Rows (2*m)) K d Z} {c : X → X → ℝ}

namespace Design
variable (D : Design S P) (r : I)

def request (h : ℕ) (hk : k ≤ m) (down incoming : Bool) : P.Request :=
  if down then D.fall r hk (if incoming then k else h)
  else D.rise r h (if incoming then k else h)

theorem edges (hc : D.Compatible c) (h : ℕ) (hk : k ≤ m) (down incoming : Bool) :
    (D.request r h hk down incoming).Edges c := by
  intro x hx y hy e i vx vy
  cases down
  · have he := hc x hx y hy e r vx vy
    exact and_congr (iff_of_true hx hy) he
  · have he := hc x hx y hy e r vx vy
    exact and_congr (iff_of_true vx vy) (not_congr (and_congr (iff_of_true hx hy) he))

theorem at_class (h : ℕ) (hk : k ≤ m) (down incoming : Bool) {x : X} (hx : x ∈ P.core)
    (ht : S.tag x = r) (i : Rows (2*m)) :
    (D.request r h hk down incoming).wanted x i = S.localRow h k down incoming x i := by
  have he : S.group x = S.owner r := congrArg S.owner ht
  have hm : D.mask r (P.site x) := ht ▸ D.sees x hx
  rw [Extension.Request.selected]
  cases down <;> cases incoming <;>
    simp [request,rise,fall,appears,hx,ht,hm,Schedule.localRow,Schedule.list,D.base,
      D.mean x hx,D.rate x hx,he,localLevel]

theorem off_class (h : ℕ) (hk : k ≤ m) (down incoming : Bool) {x : X} (hx : x ∈ P.core)
    (hg : S.group x = S.owner r) (ht : S.tag x ≠ r) (i : Rows (2*m)) :
    (D.request r h hk down incoming).wanted x i = S.outside h k down r x := by
  rw [Extension.Request.selected]
  cases down <;> by_cases hm : D.mask r (P.site x) <;>
    simp [request,rise,fall,appears,hx,ht,hm,Schedule.outside,D.base,
      D.mean x hx,D.rate x hx,hg,hi,lo]

include D in
theorem off_core (h k : ℕ) (down incoming : Bool) {x : X} (hx : x ∉ P.core)
    (i : Rows (2*m)) : S.auxiliary h k down incoming r x i = P.base x := by
  obtain ⟨hu,ha⟩ := D.outside x hx
  simp [Schedule.auxiliary,Schedule.localRow,Schedule.list,Schedule.outside,D.base,
    hu,ha,D.roof,hx,level]

theorem exact (h : ℕ) (hk : k ≤ m) (down incoming : Bool) :
    (D.request r h hk down incoming).clipped {x | S.group x = S.owner r} down =
    S.auxiliary h k down incoming r := by
  funext x i
  by_cases hx : x ∈ P.core
  · by_cases hg : S.group x = S.owner r
    · rw [Extension.Request.clipped,ite_eq_left (show x ∈ {x | S.group x = S.owner r} from hg)]
      unfold Schedule.auxiliary
      split
      next ht => exact D.at_class r h hk down incoming hx ht i
      next ht => exact D.off_class r h hk down incoming hx hg ht i
    · have ht : S.tag x ≠ r := fun e => hg (congrArg S.owner e)
      simp [Extension.Request.clipped,Schedule.auxiliary,Schedule.outside,ht,hg,D.base,D.roof,hx]
  · rw [D.off_core r _ _ _ _ hx]
    simp [Extension.Request.clipped,Extension.Request.selected,hx]

variable (E : Type) [Field E] [Fintype X] (hc : S.Supported c) (hd : D.Compatible c)
include hc hd
theorem send (h : ℕ) (hk : k ≤ m) (down : Bool) :
    Sends P c E (S.auxiliary h k down true r) (8*K+6) (6*Extension.Request.overhead c P) := by
  rw [← D.exact r h hk down true]
  exact (D.request r h hk down true).send_clipped E (hc.closed _) (D.edges r hd _ _ _ _) down

theorem receive (h : ℕ) (hk : k ≤ m) (down : Bool) :
    Receives P c E (S.auxiliary h k down false r) (8*K+6) (6*Extension.Request.overhead c P) := by
  rw [← D.exact r h hk down false]
  exact (D.request r h hk down false).receive_clipped E (hc.closed _) (D.edges r hd _ _ _ _) down

#print axioms send
#print axioms receive
end Design
end ErdosWoods.Comparison.Orders.Filtration.Clip
