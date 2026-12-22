import SpectralLocalize
import OrdersMoments

/-!
# Integer order lists clipped at independent upper and lower levels

The symmetric degree is 2m. Every round raises the upper clipping
point in all classes before lowering the lower one. The same coefficient
a controls both clipping and the final orders.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {m u a h k l p b : ℕ}

def up (h : ℕ) (i : Rows (2*m)) := min h (i.val-m)
def dn (l : ℕ) (i : Rows (2*m)) := min l (m-i.val)

def level (u a h l : ℕ) (i : Rows (2*m)) :=
  u - a * dn l i + a * up h i

theorem dn_le (l : ℕ) (i : Rows (2*m)) : dn l i ≤ m :=
  (min_le_right _ _).trans (Nat.sub_le ..)

theorem up_le (h : ℕ) (i : Rows (2*m)) : up h i ≤ m := by
  unfold up
  omega

theorem dn_rev (l : ℕ) (i : Rows (2*m)) : dn l (Fin.rev i) = up l i := by
  unfold dn up
  rw [Fin.val_rev]
  omega

theorem up_rev (h : ℕ) (i : Rows (2*m)) : up h (Fin.rev i) = dn h i := by
  unfold dn up
  rw [Fin.val_rev]
  omega

theorem stage_bounds (u a h l : ℕ) (i : Rows (2*m)) :
    u - a*l ≤ level u a h l i ∧ level u a h l i ≤ u + a*h := by
  have hl : a * dn l i ≤ a*l := Nat.mul_le_mul_left _ (min_le_left _ _)
  have hh : a * up h i ≤ a*h := Nat.mul_le_mul_left _ (min_le_left _ _)
  unfold level
  omega

theorem ceiling (u a h l : ℕ) (i : Rows (2*m)) : level u a h l i ≤ u + a*m :=
  Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul_left _ (up_le h i))

theorem raise (hk : h ≤ k) (i : Rows (2*m)) : level u a h l i ≤ level u a k l i :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_min_right _ hk)) _

theorem lower (hk : h ≤ k) (i : Rows (2*m)) : level u a l k i ≤ level u a l h i :=
  Nat.add_le_add_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (min_le_min_right _ hk)) _) _

@[simp] theorem start (u a : ℕ) (i : Rows (2*m)) : level u a 0 0 i = u := by
  simp [level,up,dn]

theorem finish (hu : a*m ≤ u) (i : Rows (2*m)) :
    level u a m m i = u-a*m + i.val*a := by
  rcases le_total i.val m with hi|hi
  · have := Nat.mul_le_mul_left a hi
    unfold level up dn
    rw [min_eq_right (Nat.sub_le ..), Nat.sub_eq_zero_of_le hi,min_eq_right (Nat.zero_le _),
      Nat.mul_sub,Nat.mul_comm i.val a]
    omega
  · unfold level up dn
    rw [Nat.sub_eq_zero_of_le hi,min_eq_right (Nat.zero_le _),
      min_eq_right (show i.val-m ≤ m by omega),Nat.mul_sub,Nat.mul_comm i.val a]
    have := Nat.mul_le_mul_left a hi
    omega

theorem real_level (hu : a*m ≤ u) (h l : ℕ) (i : Rows (2*m)) :
    (level u a h l i : ℝ) = (u:ℝ) + a * ((up h i:ℝ) - dn l i) := by
  unfold level
  rw [Nat.cast_add,Nat.cast_sub ((Nat.mul_le_mul_left a (dn_le l i)).trans hu)]
  push_cast
  ring

#print axioms finish
end ErdosWoods.Comparison.Orders.Filtration.Clip
