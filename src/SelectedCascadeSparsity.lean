import SelectedCascadeTransport
/-! Only edges within a sector, level, and end type can interact directly. -/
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

variable {R : Type} [CommRing R]

namespace Board
variable (B : Board D)

/-- Two positions on the same page, both terminal or both internal. -/
structure Colocated (i j : Point D N) : Prop where
  tag : B.tag i = B.tag j
  age : B.age i = B.age j
  tail : tail i ↔ tail j

variable {B} {i j k : Point D N}

omit [Fintype D] in
theorem Colocated.trans (h : B.Colocated i j) (g : B.Colocated j k) :
    B.Colocated i k :=
  ⟨h.tag.trans g.tag,h.age.trans g.age,h.tail.trans g.tail⟩

omit [Fintype D] in
theorem Colocated.symm (h : B.Colocated i j) : B.Colocated j i :=
  ⟨h.tag.symm,h.age.symm,h.tail.symm⟩

omit [Fintype D] in
theorem Colocated.internal {e : Hop D N} (h : B.Colocated i (src e)) :
    ¬ Board.tail i := fun hi => Fin.castSucc_ne_last e.2 (h.tail.mp hi)

end Board

namespace Kit

structure Sparse (k : Kit D N R) (B : Board D) : Prop where
  up : ∀ i j, k.up i j ≠ 0 → B.Colocated i j ∧
    (i = j ∨ (B.freq i).hi < (B.freq j).hi)
  low : ∀ i j, k.low i j ≠ 0 → B.Colocated i j ∧
    (i = j ∨ (B.freq j).lo < (B.freq i).lo)
  back : ∀ i j, k.back i j ≠ 0 → B.Colocated i j
  fore : ∀ i j, k.fore i j ≠ 0 → B.Colocated i j
  turn : ∀ i j, k.turn i j ≠ 0 → B.Colocated i j
  first : ∀ d e, k.first d e ≠ 0 → B.label d = B.label e ∧ B.time d = B.time e ∧
    (B.base e).lo ≤ (B.base d).lo
  echo : ∀ t i j, k.echo t i j ≠ 0 → B.tag i = B.tag j

variable {k : Kit D N R} {B : Board D}

omit [Fintype D] in
theorem Sparse.ordered (h : k.Sparse B) : k.Ordered B :=
  ⟨fun i j hij => (h.low i j hij).1.age,fun i _ he => (h.up i _ he).1.internal⟩

omit [Fintype D] in
theorem Sparse.map {S : Type} [CommRing S] (h : k.Sparse B) (f : R →+* S) :
    (k.map f).Sparse B := by
  constructor
  · exact fun i j e => h.up i j fun h => e (by simp [Kit.map,h])
  · exact fun i j e => h.low i j fun h => e (by simp [Kit.map,h])
  · exact fun i j e => h.back i j fun h => e (by simp [Kit.map,h])
  · exact fun i j e => h.fore i j fun h => e (by simp [Kit.map,h])
  · exact fun i j e => h.turn i j fun h => e (by simp [Kit.map,h])
  · exact fun i j e => h.first i j fun h => e (by simp [Kit.map,h])
  · exact fun t i j e => h.echo t i j fun h => e (by simp [Kit.map,h])

end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
