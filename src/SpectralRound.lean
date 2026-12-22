import SpectralRoundCosts

/-!
# Order profiles for the auxiliary lines of one round

In each class the chosen rows are raised before any are lowered.
Every other class in the same component sees the common lower or
upper endpoint. On a different component we can use either zero or
the full available range in addition to the common baseline.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}

structure Schedule (X G I : Type) (m : ℕ) where
  tag : X → I
  owner : I → G
  base : X → ℕ
  mean : X → ℕ
  rate : X → ℕ
  roof : X → ℕ
  enough : ∀ x, rate x*m ≤ mean x
  cap : ∀ x, mean x + rate x*m ≤ roof x

namespace Schedule
variable (S : Schedule X G I m)

def group (x : X) := S.owner (S.tag x)
def center (x : X) := (S.base x:ℝ) + S.mean x
def weight (x : X) := (S.rate x : ℝ)

def list (h l : ℕ) (x : X) (i : Rows (2*m)) :=
  S.base x + level (S.mean x) (S.rate x) h l i

def localRow (h k : ℕ) (down incoming : Bool) (x : X) :=
  S.list (if down ∨ incoming then k else h) (if down ∧ incoming then k else h) x

def outside (h k : ℕ) (down : Bool) (r : I) (x : X) :=
  S.base x + if S.group x = S.owner r then
    (if down then S.mean x + S.rate x*k else S.mean x - S.rate x*h)
    else if down then S.roof x else 0

def auxiliary (h k : ℕ) (down incoming : Bool) (r : I) (x : X) (i : Rows (2*m)) :=
  if S.tag x = r then S.localRow h k down incoming x i else S.outside h k down r x

theorem list_real (h l : ℕ) (x : X) (i : Rows (2*m)) :
    (S.list h l x i:ℝ) = row (S.center x) (S.weight x) h l i :=
  cast _ (S.enough _) _ _ _

theorem outside_up {x : X} {r : I} (hg : S.group x = S.owner r) (hh : h ≤ m) (k : ℕ) :
    (S.outside h k false r x:ℝ) = S.center x - S.weight x * h := by
  have he : S.rate x * h ≤ S.mean x :=
    (Nat.mul_le_mul_left _ hh).trans (S.enough x)
  simp only [outside,center,weight,hg,ite_true,Bool.false_eq_true,ite_false,Nat.cast_add,
    Nat.cast_sub he,Nat.cast_mul]
  ring

theorem outside_down {x : X} {r : I} (hg : S.group x = S.owner r) (h k : ℕ) :
    (S.outside h k true r x:ℝ) = S.center x + S.weight x * k := by
  simp [outside,center,weight,hg,add_assoc]

theorem first (x : X) (i : Rows (2*m)) :
    S.list 0 0 x i = S.base x + S.mean x := by simp [list]

theorem last (x : X) (i : Rows (2*m)) :
    S.list m m x i = S.base x + (S.mean x - S.rate x*m + i.val*S.rate x) :=
  congrArg (S.base x + ·) (finish (S.enough x) _)

#print axioms last
end Schedule
end ErdosWoods.Comparison.Orders.Filtration.Clip
