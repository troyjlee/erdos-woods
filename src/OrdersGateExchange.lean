import OrdersBacklink

/-!
# Exchanging both inputs of a convolution

Replacing dependent vectors by fresh vectors costs only the two input
deficits at height 3t. The change of the output is split into two mixed
products, each with one input at height 3t and one at the floor.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

variable {W : World L}

namespace Move

def conv (k : ℕ) (x y : Fin n → F) :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val+j.val=k then x i * y j else 0

omit [Finite F] in
theorem adjust (k : ℕ) (x y w z : Fin n → F) :
    conv k w z = conv k x y - conv k (x-w) y - conv k w (y-z) := by
  simp only [conv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  split_ifs <;> ring

abbrev Vec (W : World L) (n : ℕ) (F : Type) := W.Val (fun _ => Fin n → F)

abbrev gate (x y : Vec W n F) (k : ℕ) : W.Val (fun _ => F) :=
  fun i w => conv k (x i w) (y i w)

abbrev view (L : Series u) (a : Angle) (F : Type) [Field F] [Finite F] (t : ℝ) :
    Probe L a.all (fun _ => F) := Probe.mask a.mid 0 (up t)

theorem replace {x y w z : Vec W n F}
    (hx : Width.Side W a false 0 x) (hy : Width.Side W a true 0 y)
    (hw : Width.Side W a false 0 w) (hz : Width.Side W a true 0 z)
    (ht : 0 ≤ t) (hl : W.At (up (3*t)) (x-w)) (hr : W.At (up (3*t)) (y-z))
    (k : ℕ) (old : W.Has (view L a F t) (gate x y k)) :
    W.Has (view L a F t) (gate w z k) := by
  have le : Width.widen a (2*t) ≤ 3*t := by
    unfold Width.widen
    nlinarith [mul_le_mul_of_nonneg_right a.small ht]
  have highL : Width.Side W a false (2*t) (x-w) :=
    ⟨by positivity,hx.typed.map₂ hw.typed (fun _ a b => a-b),
      hl.cool (by simpa using le)⟩
  have highR : Width.Side W a true (2*t) (y-z) :=
    ⟨by positivity,hy.typed.map₂ hz.typed (fun _ a b => a-b),
      hr.cool (by simpa using le)⟩
  have left : W.Has (view L a F t) (gate (x-w) y k) :=
    highL.combine hy (by linarith) (fun _ => conv k)
  have right : W.Has (view L a F t) (gate w (y-z) k) :=
    hw.combine highR (by linarith) (fun _ => conv k)
  refine ((old.sub left).sub right).congr (Eventually.of_forall fun i => ?_)
  exact funext fun ω => (adjust k (x i ω) (y i ω) (w i ω) (z i ω)).symm

#print axioms replace
end Move
end ErdosWoods.Comparison.Orders.Tree
