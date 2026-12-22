import OrdersMoments
import Orders

/-!
# Triangularizations and the four packet errors

The filtered comparison in section D, specialized to one symmetric block
and any finite collection of scalar blocks. All energies are in absolute
field units. This file proves the finite summation and cancellation, and
separates these identities from the construction of a filtered test.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open Finset

namespace Layer
variable {I : Type*}

/-- Dimension of a packet span at a positive layer. -/
def count (S : Finset I) (a : I → ℕ) (l : ℕ) : ℕ :=
  #{i ∈ S | l < a i}

theorem summation (S : Finset I) (a : I → ℕ) (f : ℕ → ℝ) (f0 : f 0 = 0)
    (N : ℕ) (bound : ∀ i ∈ S, a i ≤ N) :
    ∑ i ∈ S, f (a i) = ∑ j ∈ range N, count S a j * (f (j+1) - f j) := by
  classical
  calc
    _ = ∑ i ∈ S, ∑ j ∈ range N, if j < a i then f (j+1) - f j else 0 := by
      apply sum_congr rfl
      intro i hi
      have : {j ∈ range N | j < a i} = range (a i) := by
        ext j
        simp only [mem_filter, mem_range, and_iff_right_iff_imp]
        intro h
        exact h.trans_le (bound i hi)
      rw [← sum_filter, this, sum_range_sub, f0, sub_zero]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

variable {U B : Type*}

/-- Triangularization preserves not only dimensions but the sum of any
function of the orders vanishing at zero. -/
theorem preserve (S : Finset I) (a : I → ℕ) (R : Finset U) (b : U → ℕ)
    (T : Finset B) (c : B → ℕ) (dims : ∀ l, count S a l = count R b l + count T c l)
    (f : ℕ → ℝ) (f0 : f 0 = 0) :
    (∑ i ∈ S, f (a i)) = (∑ i ∈ R, f (b i)) + ∑ i ∈ T, f (c i) := by
  let N := S.sup a + R.sup b + T.sup c
  rw [summation _ _ _ f0 N (fun i hi => by
        have := le_sup (f := a) hi
        unfold N
        omega),
      summation R _ _ f0 N (fun i hi => by
        have := le_sup (f := b) hi
        unfold N
        omega),
      summation T _ _ f0 N (fun i hi => by
        have := le_sup (f := c) hi
        unfold N
        omega)]
  simp only [dims, Nat.cast_add, add_mul, sum_add_distrib]

theorem squares {W : Type*} (L : Finset W) (measure : W → ℝ)
    (S : Finset I) (a : W → I → ℕ) (R : Finset U) (b : W → U → ℕ)
    (T : Finset B) (c : W → B → ℕ)
    (dims : ∀ w ∈ L, ∀ l, count S (a w) l = count R (b w) l + count T (c w) l) :
    (∑ i ∈ S, ∑ w ∈ L, measure w * (a w i : ℝ)^2) =
    (∑ i ∈ R, ∑ w ∈ L, measure w * (b w i : ℝ)^2) +
      ∑ i ∈ T, ∑ w ∈ L, measure w * (c w i : ℝ)^2 := by
  rw [sum_comm, sum_comm (s := R), sum_comm (s := T), ← sum_add_distrib]
  exact sum_congr rfl fun w hw =>
    preserve _ _ _ _ _ _ (dims w hw) (fun n => measure w * (n : ℝ)^2) (by simp)

end Layer

/-- The four terms in the quadratic energy W. The discriminant factor
is kept outside so that it can be cancelled simultaneously for all rows. -/
structure Profile where
  gamma : ℝ
  square : ℝ
  /-- Product B(q)R(q)/[E:ℚ]. -/
  product : ℝ
  contact : ℝ

def Profile.energy (p : Profile) (D : ℝ) :=
  p.gamma + D/2 * p.square + p.product - p.contact

/-- Quantities before cancellation. `height` here is the volume of the
metric on the leading rows, before subtracting the metric correction.
`flag` includes the factor [E:ℚ]. -/
structure Bundle (I U : Type*) where
  packets : Finset I
  scalars : Finset U
  order : I → Profile
  scalar : U → Profile
  leaves : I → ℝ
  disc : ℝ
  det : ℝ
  frame : ℝ
  symVolume : ℝ
  symSquare : ℝ
  height : ℝ
  correction : ℝ
  base : ℝ
  flag : ℝ
  target : ℝ

namespace Bundle
variable {I U : Type*} (b : Bundle I U)

def lhs := b.symVolume + ∑ h ∈ b.scalars, (b.scalar h).contact

def rhs :=
    b.base - b.correction + b.flag + (∑ h ∈ b.scalars, (b.scalar h).product) +
      (∑ i ∈ b.packets, ((b.order i).contact - (b.order i).product + b.leaves i)) +
      b.det + b.frame

def dispersion := ∑ i ∈ b.packets, (b.leaves i - (b.order i).energy b.disc)
def residue := ∑ h ∈ b.scalars, (b.scalar h).energy b.disc
def archError := (∑ i ∈ b.packets, (b.order i).gamma) -
    (∑ h ∈ b.scalars, (b.scalar h).gamma) - b.target
def metricError := b.det + b.frame - b.height
def error := b.dispersion + b.residue + b.archError + b.metricError

def Conserved : Prop :=
  (∑ i ∈ b.packets, (b.order i).square) =
    b.symSquare + ∑ h ∈ b.scalars, (b.scalar h).square

theorem reduce (sq : b.Conserved) (h : b.lhs ≤ b.rhs) :
    b.symVolume ≤ b.flag + b.height - b.correction +
      b.base + b.target + b.disc / 2 * b.symSquare + b.error := by
  unfold Conserved at sq
  simp only [lhs, rhs, error, dispersion, residue, archError, metricError, Profile.energy,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, sq] at h ⊢
  linarith only [h]

#print axioms Layer.squares
#print axioms reduce
end Bundle
end ErdosWoods.Comparison.Orders
