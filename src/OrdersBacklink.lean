import OAI.NumberTheory.Beal.Width.Cross
import OAI.NumberTheory.Beal.Segre.Read
import OAI.NumberTheory.Beal.Cone.Geometry

/-!
# Transport of convolution deficits

Exchange one or more inputs for independent reference inputs. The account
uses the full capacity of the difference reading. Decoupling recovers
exactly the cost of the original inputs in their own context.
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

abbrev Reading (L : Series u) {X : Type} [Finite X] [Nonempty X] (A : Env X) :=
  Read L (fun _ => A)

theorem backlink {C G : Reading L A} {F D : Reading L B} {E : Reading L (A.prod B)}
    {d : Asymptotic u}
    (fresh : F.right (fun _ => A) ≤ G.left (fun _ => B) ⊔ E)
    (recover : C.left (fun _ => B) ≤ G.left (fun _ => B) ⊔ E ⊔ D.right (fun _ => A))
    (bound : E.UB (G.left (fun _ => B)) d) :
    C.cost + F.cost ≤ G.cost + d := by
  have H := Read.cost_decouple fresh D recover
  have K := (bound.sup_left (G.left (fun _ => B))).cost
  rw [sup_idem,Read.cost_left] at K
  exact H.trans K

/-- Price of a scalar tap above a paid-for floor. -/
theorem rise {G : Type} [Finite G] [AddCommGroup G]
    {f : X → G} (hf : A.Typed I f) (ht : 0 ≤ t) :
    (Read.tap (up t) (fun _ => f) : Reading L A).UB ⊥
      (Asymptotic.const u (I.mass*t*Real.log (Nat.card G))) := by
  have hi : ∀ᶠ _ in u.toFilter, A.Typed I f := Eventually.of_forall fun _ => hf
  have hh := Probe.read_ub_bot (L:=L) (A:=fun _ => A) (Y:=fun _ => G)
    (f:=fun _ => f) (Eventually.of_forall fun _ => hf)
    (Probe.tap (up t))
  rw [Probe.read_tap hi] at hh
  simpa [Probe.defect_tap,Asymptotic.mk_const,max_eq_left ht] using hh

#print axioms backlink
end ErdosWoods.Comparison.Orders.Tree
