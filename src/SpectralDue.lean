import SpectralRound

/-!
# Cost of one class at an ordered pair of slots
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}

namespace Schedule
variable (S : Schedule X G I m) {x y : X} {r : I}

def product (a : X → Rows (2*m) → ℕ) (x y : X) :=
  ∑ i, (a x i:ℝ) * (a y i:ℝ)

def due (h k : ℕ) (down : Bool) (r : I) (x y : X) :=
  product (S.auxiliary h k down false r) x y -
    product (S.auxiliary h k down true r) x y

def price (h k : ℕ) (r : I) (x y : X) := S.due h k false r x y + S.due h k true r x y

theorem price_comm (h k : ℕ) (r : I) (x y : X) : S.price h k r x y = S.price h k r y x := by
  have he (a : X → Rows (2*m) → ℕ) : product a x y = product a y x :=
    sum_congr rfl fun i _ => mul_comm _ _
  unfold price due
  rw [he,he (S.auxiliary h k false true r),he (S.auxiliary h k true false r),
    he (S.auxiliary h k true true r)]

theorem inactive (h k : ℕ) (hx : S.tag x ≠ r) (hy : S.tag y ≠ r) :
    S.price h k r x y = 0 := by
  simp [price,due,product,auxiliary,hx,hy]

theorem both (h k : ℕ) (hx : S.tag x = r) (hy : S.tag y = r) :
    S.price h k r x y = -2 * (square m k - square m h) * (S.weight x * S.weight y) := by
  rw [← twin_cost (S.center x) (S.center y)]
  unfold price due product twin
  simp only [auxiliary,hx,hy,ite_true,localRow,Bool.false_eq_true,false_or,true_or,
    false_and,true_and,ite_false,list_real,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem left (h k : ℕ) (hh : h ≤ m) (hx : S.tag x = r) (hy : S.tag y ≠ r)
    (hc : S.group x = S.group y) :
    S.price h k r x y = (square m k-square m h+defect m h k) * (S.weight x * S.weight y) := by
  have hg : S.group y = S.owner r := hc.symm.trans (congrArg S.owner hx)
  rw [← separate_cost (S.center x) (S.center y)]
  unfold price due product separate
  simp only [auxiliary,hx,hy,ite_true,ite_false,localRow,Bool.false_eq_true,false_or,true_or,
    false_and,true_and,list_real,outside_up _ hg hh,outside_down _ hg,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

#print axioms left
#print axioms both
end Schedule
end ErdosWoods.Comparison.Orders.Filtration.Clip
