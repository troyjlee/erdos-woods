import SelectedCascadeLanding
import OAI.NumberTheory.Beal.Degree.LegSum
/-! Integral input polynomial arrays. These are separate from the
    jointly deformed powers sent to the product formula. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice
variable {A X D ν : Type} [Field A] [Fintype D] [Finite X] [Nonempty X]
  {ι : D → Type} (R : Rig A X ι)

structure Pulse (ν A X D : Type) [Field A] where
  y : D → X → MvPolynomial ν A
  integral : ∀ s x, y s x ∈ intPoly ν A

namespace Pulse
variable (U : Pulse ν A X D)

def trial : Trial A ν X where
  env := R.env
  tap := R.tap
  S := D
  idx _ := Fin (Nat.card X)
  site s := up (R.top s)
  coeff s j x := (U.y s x)^j.val
  sep := R.separates
  unit _ := ⟨⟨0,Nat.card_pos⟩, fun _ => pow_zero _⟩
  integral s j x := pow_mem (U.integral s x) j.val

variable {B : Type} [Field B] [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

def read (d : D) (x : X) := a.eval w (U.y d x)

def signal : Body p.lab X :=
  ∑ s, ((U.trial R).leg a p w s).atSite (up (R.top s))

theorem leg_eq (d : D) (h : ∀ x, p.av (U.read a w d x) ≤ 1) :
    (U.trial R).leg a p w d = Leg.power p.lab (U.read a w d) := by
  apply ((U.trial R).gen_leg a p w d).unique
  change (Leg.power p.lab (U.read a w d)).Gen (fun j : Fin (Nat.card X) =>
    fun x => a.eval w ((U.y d x)^j.val))
  simp_rw [map_pow]
  exact Leg.gen_power_card (L := p.lab) (f := U.read a w d) h

theorem signal_eq (h : ∀ d x, p.av (U.read a w d x) ≤ 1) :
    U.signal R a p w =
      ∑ s, (Leg.power p.lab (U.read a w s)).atSite (up (R.top s)) :=
  sum_congr rfl fun s _ => by rw [U.leg_eq R a p w s (h s)]

theorem price (h : ∀ d x, p.av (U.read a w d x) ≤ 1) :
    (U.trial R).price a p w =
      (Body.view p.lab R.tap +
      ∑ s, (Leg.power p.lab (U.read a w s)).atSite (up (R.top s))).cost R.env := by
  rw [← U.signal_eq R a p w h]
  rfl

#print axioms price
end Pulse
end ErdosWoods.Comparison.Orders.Cascade
