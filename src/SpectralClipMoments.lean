import SpectralClip

/-!
# First and second moments of clipped monomial rows
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {m u a h k l p b : ℕ}

def moment (m h : ℕ) := ∑ i : Rows (2*m), (up h i : ℝ)
def square (m h : ℕ) := ∑ i : Rows (2*m), (up h i : ℝ)^2
def passed (m h : ℕ) := ∑ i : Rows (2*m), if i.val - m ≤ h then (1:ℝ) else 0

theorem dn_total (m l : ℕ) (f : ℕ → ℝ) :
    ∑ i : Rows (2*m), f (dn l i) = ∑ i : Rows (2*m), f (up l i) := by
  rw [← Equiv.sum_comp (Fin.revPerm (n:=2*m+1)) (fun i => f (dn l i))]
  exact sum_congr rfl fun i _ => congrArg f (dn_rev l i)

theorem center (m h : ℕ) :
    ∑ i : Rows (2*m), ((up h i:ℝ) - dn h i) = 0 := by
  rw [sum_sub_distrib,dn_total m h (fun a => (a:ℝ)),sub_self]

theorem deviation (m h : ℕ) :
    ∑ i : Rows (2*m), ((up h i:ℝ) - dn h i)^2 = 2*square m h := by
  have he (i : Rows (2*m)) :
      ((up h i:ℝ) - dn h i)^2 = (up h i:ℝ)^2 + (dn h i:ℝ)^2 := by
    rcases le_total i.val m with hi|hi
    · simp [up,Nat.sub_eq_zero_of_le hi]
    · simp [dn,Nat.sub_eq_zero_of_le hi]
  simp_rw [he]
  rw [sum_add_distrib,dn_total m h (fun a => (a:ℝ)^2),two_mul (square m h)]
  rfl

theorem full (m : ℕ) : 2*square m m = J (2*m)/2 := by
  have he (i : Rows (2*m)) :
      (up m i:ℝ) - dn m i = q (2*m) 0 1 i.val := by
    unfold up dn q
    rw [min_eq_right (show i.val-m ≤ m by omega),min_eq_right (Nat.sub_le _ _)]
    rcases le_total i.val m with hi|hi
    · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_sub hi]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_sub hi]; push_cast; ring
  rw [← deviation]
  simp_rw [he]
  rw [← Finset.sum_range (fun i => q (2*m) 0 1 i ^ 2)]
  simpa using ErdosWoods.Comparison.Orders.Symmetric.square (2*m) 0 1

theorem cap (m h : ℕ) : passed m h ≤ rank (2*m) := by
  calc
    _ ≤ ∑ _i : Rows (2*m), (1:ℝ) := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp [ErdosWoods.Comparison.Orders.Symmetric.rank]

@[simp] theorem square_start (m : ℕ) : square m 0 = 0 := by simp [square,up]

#print axioms full
end ErdosWoods.Comparison.Orders.Filtration.Clip
