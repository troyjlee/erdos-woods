import Three.Charts.Admitted

/-! # Lattice order for the four tests -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom LatticeData)
variable {T : w673368} {s : Scale} {k m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}

open w403962.w300987 (w440872 w303583)
open Arithmetic (OriginBound)


variable {V : Type} [Lattice V] (val : Atom T → V)

def value (s : Scale) (val : Atom T → V) (b : Bool) (x : Expr T) : V :=
  (expand T s b x).eval val

theorem le_box (s : Scale) (b : Bool) (x : Expr T) :
    value s val b x ≤ (G.w816080.M T.dep s.base : w689164 (Atom T)).eval val := by
  rw [value,expand,w689164.w979088]
  induction x with
  | atom a =>
    cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y hx hy => exact sup_le hx hy
  | inf x y hx _ => exact inf_le_left.trans hx

namespace Test
variable (a : Test T w)

theorem split : a.target =
    (a.f.P ⊓ a.shifted) ⊔ (.atom (.c a.r.ω a.r.γ) : Expr T) := by
  rw [target,v922959.K,a.factor]
  rfl

theorem body_le (s : Scale) :
    value s val false a.f.P ⊓ value s val false a.shifted ≤
      value s val false a.target := by
  rw [a.split]
  exact le_sup_left

theorem cap (s : Scale) (a₀ : T.V → ℝ) :
    (value s val true (a.src a₀) ⊔ value s val false a.target) ⊓
      val (G.w816080.v036057 T.dep s.base a.r.ω a.r.γ) ≤ value s val false a.target := by
  refine (inf_le_inf_right _ (sup_le (le_box val s true (a.src a₀))
    (le_box val s false a.target))).trans ?_
  rw [a.split]
  exact le_sup_left.trans le_sup_right

end Test
end ErdosWoods.Three.Charts
