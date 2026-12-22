import OrdersTensorTail

/-! # Comparing nonuniform depths to both neighboring constant profiles -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep

open Real Finset
open scoped Classical BigOperators

variable {R : Type} [Fintype R] [Nonempty R]
variable {a x y : R → ℝ} {f : (R → ℝ) → ℝ}
variable {p : R → Finset R} {T ε δ B V L : ℝ}

def density (a x : R → ℝ) := 𝔼 i, x i * a i

def discrepancy (f : (R → ℝ) → ℝ) (a x : R → ℝ) := f x - density a x

def valid (p : R → Finset R) (T : ℝ) (x : R → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ T) ∧ (∀ i, ∀ j ∈ p i, x i ≤ x j)

/-- The hypotheses are local in the depth cube. The sweep is needed only
  when both profiles respect the predecessor order. -/
structure Accurate (p : R → Finset R) (T ε V L : ℝ) (f : (R → ℝ) → ℝ) (a : R → ℝ) : Prop where
  control : ∀ i, a i ≤ V
  size : 0 ≤ V
  loss : 0 ≤ L
  uniform : ∀ t, 0 ≤ t → t ≤ T → |discrepancy f a (fun _ => t)| ≤ ε
  mono : ∀ x y, valid p T x → valid p T y → x ≤ y → f x ≤ f y
  sweep : ∀ x y, valid p T x → valid p T y → x ≤ y →
    f y ≤ f x + 𝔼 i, (y i - x i) * (a i+L)

namespace Accurate
variable (F : Accurate p T ε V L f a)

omit [Nonempty R] in
include F in
theorem paid (hx : valid p T x) (hy : valid p T y) (h : x ≤ y) :
    discrepancy f a y ≤ discrepancy f a x + (𝔼 i, (y i - x i)) * L := by
  have hh := F.sweep x y hx hy h
  simp only [mul_add,Finset.expect_add_distrib,sub_mul,Finset.expect_sub_distrib] at hh
  simp only [discrepancy,density,Finset.expect_mul,sub_mul,Finset.expect_sub_distrib]
  linarith only [hh]

omit [Nonempty R] in
include F in
theorem clipped (hx : valid p T x) (hy : valid p T y) (h : x ≤ y) :
    discrepancy f a x ≤ discrepancy f a y + (𝔼 i, (y i - x i)) * V := by
  have hh : (𝔼 i, (y i-x i)*a i) ≤ (𝔼 i, (y i-x i)*V) :=
    expect_le_expect fun i _ => mul_le_mul_of_nonneg_left (F.control i) (sub_nonneg.mpr (h i))
  simp only [sub_mul,Finset.expect_sub_distrib] at hh
  simp only [discrepancy,density,Finset.expect_mul,sub_mul,Finset.expect_sub_distrib]
  linarith only [hh,F.mono x y hx hy h]

omit [Fintype R] [Nonempty R] in
theorem constant_valid {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) : valid p T (fun _ => t) :=
  ⟨fun _ => ⟨ht,ht'⟩,fun _ _ _ => le_rfl⟩

omit [Fintype R] [Nonempty R] in
theorem high_valid {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) (hx : valid p T x) :
    valid p T (fun i => max (x i) t) :=
  ⟨fun i => ⟨le_max_of_le_right ht,max_le (hx.1 i).2 ht'⟩,fun i j h =>
    max_le_max (hx.2 i j h) le_rfl⟩

omit [Fintype R] [Nonempty R] in
theorem low_valid {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) (hx : valid p T x) :
    valid p T (fun i => min (x i) t) :=
  ⟨fun i => ⟨le_min (hx.1 i).1 ht,min_le_of_right_le ht'⟩,fun i j h =>
    min_le_min (hx.2 i j h) le_rfl⟩

#print axioms paid
#print axioms clipped
end Accurate
end ErdosWoods.Comparison.Orders.Tree.Sweep
