import SpectralDue

/-!
# Summing the class costs across a uniform clipping mesh

Equal classes give the lower sign and have no mesh error. Unequal
classes contribute two ordered changes, one from each end. Their
uncovered cost is the clipped moment defect.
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

variable [Fintype I]

def weightPair (x y : X) := S.weight x * S.weight y
def signedPair (x y : X) := if S.tag x = S.tag y then -S.weightPair x y else S.weightPair x y

theorem class_cost (h k : ℕ) (hh : h ≤ m) (hc : S.group x = S.group y) :
    ∑ r, S.price h k r x y = 2*(square m k-square m h) * S.signedPair x y +
    (if S.tag x = S.tag y then 0 else 2 * defect m h k * S.weightPair x y) := by
  by_cases he : S.tag x = S.tag y
  · rw [sum_eq_single (S.tag y),S.both h k he rfl]
    · simp [signedPair,weightPair,he]
    · exact fun r _ hr => S.inactive h k (he ▸ Ne.symm hr) (Ne.symm hr)
    · simp
  · let t := (square m k-square m h+defect m h k) * (S.weight x * S.weight y)
    have heq (r : I) : S.price h k r x y =
        (if S.tag x = r then t else 0) + (if S.tag y = r then t else 0) := by
      by_cases hx : S.tag x = r
      · subst r
        rw [ite_eq_left rfl,ite_eq_right (Ne.symm he),add_zero]
        exact S.left h k hh rfl (Ne.symm he) hc
      by_cases hy : S.tag y = r
      · rw [ite_eq_left hy,ite_eq_right hx,zero_add,S.price_comm,
          S.left h k hh hy hx hc.symm,mul_comm (S.weight y)]
      · rw [ite_eq_right hx,ite_eq_right hy,S.inactive h k hx hy,zero_add]
    simp_rw [heq]
    simp [t,sum_add_distrib,signedPair,weightPair,he]
    ring

def paid (n d : ℕ) (x y : X) :=
  ∑ j ∈ range n, ∑ r, S.price (j*d) ((j+1)*d) r x y

theorem mesh (hn : m = n*d) (hc : S.group x = S.group y) :
    S.paid n d x y = J (2*m)/2 * S.signedPair x y +
      if S.tag x = S.tag y then 0 else
        2*(∑ j ∈ range n, defect m (j*d) ((j+1)*d))*S.weightPair x y := by
  have he : ∑ j ∈ range n, (square m ((j+1)*d)-square m (j*d)) = square m m := by
    rw [sum_range_sub (fun j => square m (j*d)),← hn,zero_mul,square_start,sub_zero]
  unfold paid
  rw [sum_congr rfl (fun j hj => S.class_cost (j*d) ((j+1)*d)
    (by rw [hn]; exact Nat.mul_le_mul_right _ (mem_range.mp hj).le) hc)]
  rw [sum_add_distrib,← sum_mul,← mul_sum,he,full]
  by_cases h : S.tag x = S.tag y <;> simp [h,sum_mul,mul_sum]

#print axioms mesh
end Schedule
end ErdosWoods.Comparison.Orders.Filtration.Clip
