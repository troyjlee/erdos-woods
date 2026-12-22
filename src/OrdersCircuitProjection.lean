import OrdersC3Lower
import OrdersCircuits

/-!
# Reduction of the integral computation in finite rings

A fixed additive evaluation on each coordinate suffices. The only
multiplicativity assumption is on the declared bilinear gate.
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


variable (φ : b → 𝓞 K →+ G)

def reduce (x : b → X → 𝓞 K) (w : X) := ∑ i, φ i (x i w)

def Correct (m : b → b → b → 𝓞 K) : Prop :=
  ∀ x y : b → 𝓞 K,
    (∑ i, φ i (∑ j : b × b, m i j.1 j.2 * x j.1 * y j.2)) =
    (∑ i, φ i (x i)) * (∑ i, φ i (y i))

def Checks : {s : Shape} → {I : Sector} → {q : Direction η s I} → Circuit K b A q → Prop
  | _,_,_,.leaf _ _ => True
  | _,_,_,.fork x y _ _ m => Checks x ∧ Checks y ∧ Correct φ m

omit [NumberField K] [Finite X] [Nonempty X] [Finite G] in
theorem reduce_typed {x : b → X → 𝓞 K} (h : ∀ i, A.Typed I (x i)) :
    A.Typed I (reduce φ x) := by
  intro a b hab
  exact Finset.sum_congr rfl fun i _ => congrArg (φ i) (h i hab)

theorem evaluate (C : Circuit K b A q) (hc : C.Checks φ)
    (hw : W.Sees ((C.background t).read L) w) :
    Batch.Product W t q
      (fun j i y => reduce φ (C.terminal j) (w i y))
      (fun i y => reduce φ C.out (w i y)) := by
  induction C with
  | leaf => rfl
  | @fork a ha l r q₁ q₂ x y z tz m il ir =>
    obtain ⟨h₁,h₂,h₃⟩ := (show x.Checks φ ∧ y.Checks φ ∧ Correct φ m from hc)
    have hh := hw.assigns
    rw [background,Test.read_add,Test.read_add,Test.read_add,Test.read_sum,World.sees_sup,
      World.sees_sup,World.sees_sup,World.sees_finset_sup] at hw
    refine ⟨_,_,il h₁ hw.1.1.1,ir h₂ hw.1.1.2,?_⟩
    refine ⟨hh.typed (Eventually.of_forall fun _ => reduce_typed φ tz),
      hh.zero.map (fun _ => reduce φ z),?_⟩
    have hseen (i : b) := hw.2.2 i (Finset.mem_univ i)
    have he (i : b) :
        Digit.Seen W a t
          (fun k u => φ i (- (residual x y z tz m i).x (w k u))) := by
      have h := hseen i
      rw [Test.read_tap, Tap.sees_read] at h
      exact h.2.neg.send_exact (fun _ => φ i)
    have hs := World.has_sum (d:=Finset.univ) (fun i _ => he i)
    apply hs.congr
    refine Eventually.of_forall fun k => funext fun ω => ?_
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.mul_apply,residual,neg_sub,map_sub,
      Finset.sum_sub_distrib,reduce,out]
    exact congrArg (· - _) (h₃ (fun i => x.out i (w k ω)) (fun i => y.out i (w k ω)))

def literal (C : Circuit K b A q) (t : ℝ) : Test K A :=
  ∑ i, Test.tap ⟨.full I,C.out i,C.typed i,0⟩ t

theorem reduce_literal (C : Circuit K b A q) (hw : W.Sees ((C.literal t).read L) w) :
    W.At (up t) (fun i y => reduce φ C.out (w i y)) := by
  rw [literal,Test.read_sum,World.sees_finset_sup] at hw
  have h (i : b) : W.At (up t) (fun k y => φ i (C.out i (w k y))) := by
    have hv := hw.2 i (Finset.mem_univ _)
    rw [Test.read_tap,Tap.sees_read] at hv
    exact World.at_of_mask le_rfl
      (hw.1.typed (Eventually.of_forall fun _ => (C.typed i).post _))
      (hv.2.send_exact fun _ => φ i)
  convert (World.at_sum (d:=Finset.univ) fun i _ => h i) using 1
  funext i y
  simp [reduce]

#print axioms evaluate
end Circuit
end ErdosWoods.Comparison.Orders.Tree
