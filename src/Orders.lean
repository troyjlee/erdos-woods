import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-column normalization for independent orders

We use the normalization in §9, equation (4), of Hexagon 2612.04228v2.
The finite set of places contains the support. At each place `scale` includes
the place weight and log p. Local inputs are in valuation units with v(p) = 1.
The archimedean cost in each column is half the corresponding quadratic form.
-/

set_option autoImplicit false
noncomputable section

namespace ErdosWoods.Comparison.Orders
open Finset

structure Totals where
  /-- Integrated relative volumes. -/
  V : ℝ
  /-- Twice the height cost of the flags. -/
  W : ℝ
  /-- The two columns of evaluated heights. -/
  H : ℝ
  /-- The archimedean fee. -/
  A : ℝ
  /-- Relative scalar contacts and differents. -/
  C : ℝ

def Totals.Bound (t : Totals) : Prop :=
  t.V ≤ t.W + t.H + t.A + t.C

/-- The two values of `Bool` index the embeddings of the real quadratic
coefficient field. `square σ` denotes the integral of the squared order. -/
structure Columns (V : Type*) where
  places : Finset V
  scale : V → ℝ
  volume : V → ℝ
  contact : V → ℝ
  different : V → Bool → ℝ
  flag : V → ℝ
  flagHeight : V → ℝ
  square : Bool → ℝ
  height : Bool → ℝ
  arch : Bool → ℝ

variable {V : Type*}

namespace Columns

def fee (s : Columns V) (v : V) : ℝ :=
  s.contact v / 2 + (∑ σ, s.different v σ * s.square σ) / 4

def totals (s : Columns V) : Totals where
  V := ∑ v ∈ s.places, s.scale v * s.volume v
  W := ∑ v ∈ s.places, s.scale v * (2 * s.flag v * s.flagHeight v)
  H := ∑ σ, s.height σ
  A := ∑ σ, s.arch σ
  C := ∑ v ∈ s.places, s.scale v * s.fee v

theorem normal_form (s : Columns V) : s.totals.Bound ↔
    ∑ v ∈ s.places, s.scale v * (s.volume v - s.fee v - 2 * s.flag v * s.flagHeight v)
      ≤ (∑ σ, s.height σ) + ∑ σ, s.arch σ := by
  simp only [Totals.Bound, totals, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith only [h]

end Columns

/-- A constant-degree surjection. This form permits averaging over Galois
automorphisms, without assuming the absolute degree has a prescribed value. -/
structure Lifts (G : Type*) [Fintype G] where
  col : G → Bool
  degree : ℕ
  pos : 0 < degree
  count (σ : Bool) : #{g | col g = σ} = degree

namespace Lifts
variable {G : Type*} [Fintype G]

theorem sum (l : Lifts G) (f : Bool → ℝ) :
    (∑ g, f (l.col g)) = l.degree * ∑ σ, f σ := by
  classical
  calc
    _ = ∑ g, ∑ σ, if l.col g = σ then f σ else 0 := by simp
    _ = ∑ σ, ∑ g, if l.col g = σ then f σ else 0 := sum_comm
    _ = ∑ σ, (l.degree:ℝ) * f σ := by
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_filter, sum_const, l.count, nsmul_eq_mul]
    _ = _ := (mul_sum ..).symm

theorem card (l : Lifts G) : (Fintype.card G : ℝ) = 2 * l.degree := by
  have h := l.sum (fun _ => 1)
  simpa [mul_comm] using h
end Lifts

/-- The local absolute data before the change of coefficients. -/
structure Absolute (V : Type*) where
  volume : V → ℝ
  contact : V → ℝ
  different : V → ℝ

namespace Absolute
variable {G : Type*} [Fintype G]

def gain (a : Absolute V) (s : Columns V) (l : Lifts G) (v : V) : ℝ :=
  a.volume v - a.contact v / 2 - a.different v * (∑ g, s.square (l.col g)) / 4

/-- Comparison in the absolute frame, multiplied by the absolute degree.
The chosen lifts of each column use the same height and archimedean fee. -/
def Bound (a : Absolute V) (s : Columns V) (l : Lifts G) : Prop :=
  ∑ v ∈ s.places, s.scale v *
    (a.gain s l v - Fintype.card G * s.flag v * s.flagHeight v)
    ≤ (∑ g, s.height (l.col g)) + ∑ g, s.arch (l.col g)

def extra (a : Absolute V) (s : Columns V) (v : V) : ℝ :=
  (∑ σ, (a.different v - s.different v σ) * s.square σ) / 2

/-- The two local change-of-basis identities of Lemma 10.3. -/
structure Change (a : Absolute V) (s : Columns V) (l : Lifts G) (v : V) : Prop where
  volume : a.volume v = l.degree * (s.volume v + a.extra s v)
  contact : a.contact v = l.degree * (s.contact v + a.extra s v)

theorem gain_eq {a : Absolute V} {s : Columns V} {l : Lifts G} {v : V}
    (h : a.Change s l v) :
    a.gain s l v = l.degree * (s.volume v - s.fee v) := by
  rw [gain, h.volume, h.contact, l.sum s.square, Columns.fee, extra]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

theorem descent {a : Absolute V} {s : Columns V} {l : Lifts G}
    (change : ∀ v ∈ s.places, a.Change s l v) (h : a.Bound s l) :
    s.totals.Bound := by
  rw [Columns.normal_form]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr l.pos : (0:ℝ) < l.degree)
  rw [mul_add, ← l.sum s.height, ← l.sum s.arch, mul_sum]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun v hv => ?_
  rw [gain_eq (change v hv), l.card]
  ring
end Absolute

#print axioms Absolute.descent
end ErdosWoods.Comparison.Orders
