import OrdersDelta
import OrdersPrepared

/-!
# Coordinatewise congruences of an arbitrary integral circuit
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}

variable {f : 𝓞 K →+* G}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {y : Signal W Y} {m₀ : b → b → b → 𝓞 K}

abbrev ink (f : 𝓞 K →+* G) (C : Circuit K b A q) (w : Signal W X) (k : b) :
    Signal W G := fun i ω => f (C.out k (w i ω))

omit [Finite G] in
theorem cold (C : Circuit K b A q) (f : 𝓞 K →+* G) (h : W.Sees ((C.background H).read L) w)
    (k : b) : Warm W I 0 (C.ink f w k) := by
  have ha := h.assigns
  have ht := ha.typed (Eventually.of_forall fun _ => (C.typed k).post f)
  have hz := ha.zero.map (fun _ => f ∘ C.out k)
  exact ⟨ht,hz,by rw [up_zero];exact hz⟩

theorem slot_project (f : 𝓞 K →+* G) {ha : a.η = η}
    {x : Circuit K b A q₁} {z : Circuit K b A q₂}
    {d : b → X → 𝓞 K} {hd : ∀ k, A.Typed a.mid (d k)}
    (hw : W.Sees (((fork (ha:=ha) x z d hd m₀).background H).read L) w) (k : b) :
    Digit.Projects W a H
      (Digit.poly (fun i j => f (m₀ k i j)) (x.ink f w) (z.ink f w))
      (fun i ω => f (d k (w i ω))) := by
  have has := hw.assigns
  refine ⟨has.typed (Eventually.of_forall fun _ => (hd k).post f),
    has.zero.map (fun _ => f ∘ d k),?_⟩
  rw [background,Test.read_add,World.sees_sup,Test.read_sum,World.sees_finset_sup] at hw
  have h := hw.2.2 k (Finset.mem_univ _)
  rw [Test.read_tap,Tap.sees_read] at h
  have hr : Digit.Seen W a H (fun i ω => f (-(residual x z d hd m₀ k).x (w i ω))) :=
    h.2.neg.send_exact fun _ => f.toAddMonoidHom
  refine hr.congr (Eventually.of_forall fun i => funext fun ω => ?_)
  simp [Digit.poly,dye,ink,Pi.sub_apply,Finset.sum_apply,residual]

#print axioms slot_project
end Circuit
end ErdosWoods.Comparison.Orders.Tree
