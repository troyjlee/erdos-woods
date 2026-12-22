import SelectedCascadeBoard
/-! Finite sums for column propagation over any coefficient ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

variable {B : Board D} {R : Type} [CommRing R]

/-- Constants and simultaneous response tables.  Polynomial approximations and
    exact complex responses use the very same formulas. -/
structure Kit (D : Type) (N : ℕ) (R : Type) where
  up : Matrix (Point D N) (Point D N) R
  low : Matrix (Point D N) (Point D N) R
  fore : Matrix (Point D N) (Point D N) R
  back : Matrix (Point D N) (Point D N) R
  turn : Matrix (Point D N) (Point D N) R
  first : Matrix D D R
  scale : Hop D N → R
  front : D → R
  echo : ℝ → Matrix (Point D N) (Point D N) R
  all : Matrix (Point D N) (Point D N) R

namespace Kit
variable (k : Kit D N R) (B : Board D) (v : Point D N → R)
  (δ : R) (x y z : Point D N → R)

def wire (e : Hop D N) := k.scale e * v (dst e)

def mask (t : ℝ) (e : Hop D N) := if B.age (src e) = t then k.wire v e else 0

def feed (t : ℝ) (e : Hop D N) :=
  ((k.back *ᵥ y) (src e) - (k.fore *ᵥ x) (src e)) -
    ∑ h, k.turn (src e) (src h) * k.mask B v t h * (k.low *ᵥ z) (dst h)

def reflect (t : ℝ) (i : Point D N) :=
  ∑ c, k.echo t i (dst c) * k.mask B v t c * k.feed B v x y z t c

def line (i : Point D N) (e : Hop D N) (j : Point D N) :=
  if i = src e ∧ j = dst e then v (dst e)
  else δ * (k.up i (src e) * k.mask B v (B.age i) e * k.low (dst e) j)

def advance (i : Point D N) := x i +
  ((∑ e, ∑ j, k.line B v δ i e j * z j) +
   ∑ e, δ * (k.up i (src e) * k.mask B v (B.age i) e) *
    k.reflect B v x y z (B.age i) (dst e))

def run (n : ℕ) := (k.advance B v δ x y)^[n] 0

def signal := k.run B v δ x y (Fintype.card (Point D N))

def plus (d : D) :=
  (∑ e : Hop D N, k.low (root d) (dst e) * z (dst e)) +
  ∑ t ∈ Aged.future (B.age (N:=N)) (B.time d), k.reflect B v x y z t (root d)

def row (d : D) := z (root d) + δ * (k.first *ᵥ k.plus B v x y z) d

def top (d e : D) :=
  if d = e then 1 else δ * (k.front d * k.low (root d) (root e))

def reading (d : D) :=
  v (root d) * ∑ e, k.top δ d e * k.row B v δ x y z e

def output := k.reading B v δ x y (k.signal B v δ x y)

def hessian : Matrix D D R :=
  of fun d e => δ * (k.front d * v (root d)) * k.all (root d) (root e) *
    (k.front e * v (root e))

structure Ordered (k : Kit D N R) (B : Board D) : Prop where
  low : ∀ i j, k.low i j ≠ 0 → B.age i = B.age j
  top : ∀ i e, k.up i (src e) ≠ 0 → ¬ Board.tail i

end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
