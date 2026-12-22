import OrdersGradientLeaf
import OAI.NumberTheory.Beal.Width.Pure

/-!
# Varying the leaf temperatures in a field tree

Playback at (c,d,b) raises the height of every projection by c and
taps index i at depth j at temperature d−2^j b i. The signs and sizes of
the constants are left unrestricted for interpolation.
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

variable {W : World L} {H c d b α β γ : ℝ}
namespace Batch
variable {P : Batch L I n F}


inductive Walk (H : ℝ) : {I : Sector} → {n : ℕ} → Batch L I n F → Type 1
  | leaf (I : Sector) (n : ℕ) : Walk H (initial L I n F)
  | fork {a : Angle} {n : ℕ} {P : Batch L a.left n F} {Q : Batch L a.right n F}
      (l : Walk H P) (r : Walk H Q) : Walk H (pair P Q H)

namespace Walk

def tune (c d b : ℝ) : {I : Sector} → {n : ℕ} → {P : Batch L I n F} →
    Walk H P → Reading L P.env
  | _, _, _, .leaf _ n =>
    Finset.univ.sup fun i : Fin n => Read.tap (up (d-b*i)) fun _ x => x i
  | _, _, _, .fork (a:=a) (P:=P) (Q:=Q) l r =>
    Fragment.attach
      ((tune c d (2*b) l).left (fun _ => Q.env) ⊔ (tune c d (2*b) r).right (fun _ => P.env))
      a.all a.mid (H+c) (arms P Q).polynomial

variable {a : Angle} {P₁ : Batch L a.left n F} {P₂ : Batch L a.right n F}

theorem leaf_sees {w : Signal W (Fin n → F)}
    (hw : W.Assigns (fun _ => Env.atom I (Fin n → F)) w) :
    W.Sees ((leaf (L:=L) (F:=F) (H:=H) I n).tune c d b) w ↔
      ∀ j : Fin n, W.At (up (d-b*j)) (fun i y => w i y j) := by
  erw [tune,World.sees_finset_sup]
  refine (and_iff_right hw).trans (forall_congr' fun j => ?_)
  simp only [Finset.mem_univ, forall_true_left]
  erw [World.sees_tap]
  exact and_iff_right hw

theorem pair_sees (l : Walk H P₁) (r : Walk H P₂)
    {w : Signal W ((P₁.X × P₂.X) × (Fin (2*n) → F))}
    (hw : W.Assigns (fun _ => (pair P₁ P₂ H).env) w) :
    W.Sees ((fork l r).tune c d b) w ↔
      W.Sees (l.tune c d (2*b)) (fun i y => (w i y).1.1) ∧
      W.Sees (r.tune c d (2*b)) (fun i y => (w i y).1.2) ∧
      W.Has (Probe.mask (I:=a.all) a.mid 0 (up (H+c)))
        (fun i y => (arms P₁ P₂).polynomial (w i y).1 - (w i y).2) := by
  have h := (World.assigns_prod.mp hw).1
  erw [tune, Fragment.attach, World.sees_sup, Read.left,
    World.sees_comap (Eventually.of_forall fun _ => Env.local_fst), World.sees_sup,
    Read.left,Read.right, World.sees_comap (Eventually.of_forall fun _ => Env.local_fst),
    World.sees_comap (Eventually.of_forall fun _ => Env.local_snd),
    Fragment.sees_residual a.mid_le (arms P₁ P₂).typed_polynomial]
  exact ⟨fun ⟨⟨_,⟨_,x⟩,_,y⟩,_,z⟩ => ⟨x,y,z⟩,fun ⟨x,y,z⟩ => ⟨⟨hw,⟨h,x⟩,h,y⟩,hw,z⟩⟩

end Walk
end Batch
end ErdosWoods.Comparison.Orders.Tree
