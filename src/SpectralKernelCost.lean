import SpectralMesh

/-!
# From pairwise calculations to the total cost of the auxiliary lines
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

variable [Fintype X] (c : X → X → ℝ)

def eval (f : X → X → ℝ) := ∑ x, ∑ y, c x y * f x y

theorem eval_sum {α : Type} (s : Finset α) (f : α → X → X → ℝ) :
    ∑ i ∈ s, eval c (f i) = eval c (fun x y => ∑ i ∈ s, f i x y) := by
  unfold eval
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

theorem eval_add (f g : X → X → ℝ) :
    eval c (fun x y => f x y + g x y) = eval c f + eval c g := by
  simp [eval,mul_add,sum_add_distrib]

theorem eval_sub (f g : X → X → ℝ) :
    eval c (fun x y => f x y - g x y) = eval c f - eval c g := by
  simp [eval,mul_sub,sum_sub_distrib]

theorem eval_product (a : X → Rows (2*m) → ℕ) :
    tally a (Cost.form c) = -eval c (product a) := by
  unfold tally Cost.form
  rw [sum_neg_distrib]
  exact congrArg Neg.neg (eval_sum c univ (fun i x y => (a x i:ℝ) * a y i))

def expense (h k : ℕ) (down : Bool) (r : I) :=
  tally (S.auxiliary h k down true r) (Cost.form c) -
  tally (S.auxiliary h k down false r) (Cost.form c)

theorem expense_eq (h k : ℕ) (down : Bool) (r : I) :
    S.expense c h k down r = eval c (S.due h k down r) := by
  unfold expense due
  rw [eval_product,eval_product,eval_sub]
  ring

variable [Fintype I]

def phase (h k : ℕ) (down : Bool) := ∑ r, S.expense c h k down r

def round (h k : ℕ) := S.phase c h k false + S.phase c h k true

theorem round_eq (h k : ℕ) :
    S.round c h k = eval c (fun x y => ∑ r, S.price h k r x y) := by
  unfold round phase
  rw [← sum_add_distrib,← eval_sum c _ (S.price h k)]
  refine sum_congr rfl fun r _ => ?_
  rw [expense_eq,expense_eq]
  exact (eval_add c _ _).symm

def bill (n d : ℕ) := ∑ j ∈ range n, S.round c (j*d) ((j+1)*d)

theorem bill_eq (n d : ℕ) : S.bill c n d = eval c (S.paid n d) := by
  unfold bill
  simp_rw [round_eq]
  exact eval_sum c _ (fun j x y => ∑ r, S.price (j*d) ((j+1)*d) r x y)

#print axioms bill_eq
end Schedule
end ErdosWoods.Comparison.Orders.Filtration.Clip
