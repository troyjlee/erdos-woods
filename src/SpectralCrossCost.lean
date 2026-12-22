import SpectralAlign

/-!
# Exact cost of comparing two scalar orders

The quadratic functional uses the negative of the supplied matrix.
Only its off-diagonal entries matter in a comparison. We use ordered
pairs so symmetry of the coefficients is unnecessary.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X ι : Type} [Field E] [Fintype X] [Fintype ι] {K d : ℕ}

namespace Cost
variable (c : X → X → ℝ)

def form (a : X → ℕ) :=
  -∑ x, ∑ y, c x y * ((a x : ℝ) * (a y : ℝ))

def gap (a b : X → ℕ) (x y : X) := (a x - b x) * (b y - a y)

def loss (a b : X → ℕ) :=
  ∑ x, ∑ y, (c x y + c y x) * (gap a b x y : ℝ)

omit [Fintype X] in
theorem products (a b : X → ℕ) (x y : X) :
    (min (a x) (b x) : ℕ) * min (a y) (b y) + max (a x) (b x) * max (a y) (b y) =
    a x * a y + b x * b y + (gap a b x y + gap a b y x) := by
  apply Nat.cast_injective (R:=ℤ)
  unfold gap
  rcases le_total (a x) (b x) with hx|hx <;> rcases le_total (a y) (b y) with hy|hy
  · simp [min_eq_left hx,min_eq_left hy,max_eq_right hx,max_eq_right hy,
      Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le hy]
  · simp only [min_eq_left hx,min_eq_right hy,max_eq_right hx,max_eq_left hy,
      Nat.sub_eq_zero_of_le hx,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
      Nat.cast_sub hy,Nat.cast_sub hx]
    ring
  · simp only [min_eq_right hx,min_eq_left hy,max_eq_left hx,max_eq_right hy,
      Nat.sub_eq_zero_of_le hy,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
      Nat.cast_sub hy,Nat.cast_sub hx]
    ring
  · simp [min_eq_right hx,min_eq_right hy,max_eq_left hx,max_eq_left hy,
      Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le hy,add_comm]

theorem exchange (a b : X → ℕ) :
    form c a + form c b = form c (fun x => min (a x) (b x)) +
      form c (fun x => max (a x) (b x)) + loss c a b := by
  have hh : loss c a b = ∑ x, ∑ y, c x y * (((gap a b x y + gap a b y x : ℕ) : ℝ)) := by
    simp only [loss, add_mul, Nat.cast_add,mul_add,sum_add_distrib]
    congr 1
    rw [sum_comm]
  rw [hh]
  unfold form
  simp only [← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hp := congrArg (fun v : ℕ => c x y * (v:ℝ)) (products a b x y)
  simp only [Nat.cast_add,Nat.cast_mul,mul_add] at hp
  rw [Nat.cast_add]
  linear_combination hp

def price (a b : X → ι → ℕ) :=
  ∑ i, loss c (fun x => a x i) (fun x => b x i)

theorem compare (a b : X → ι → ℕ) :
    tally a (form c) + tally b (form c) =
    tally (small a b) (form c) + tally (large a b) (form c) + price c a b := by
  simp only [tally,price,← sum_add_distrib]
  exact sum_congr rfl fun i _ => exchange c (fun x => a x i) (fun x => b x i)

#print axioms compare
end Cost
end ErdosWoods.Comparison.Orders.Filtration
