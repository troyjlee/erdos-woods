import OrdersResidualDigits

/-!
# The non-leading part of a product in a truncated uniformizer ring

The contribution at the requested index is a field convolution.
Every other contribution either has smaller total index or uses
a correcting digit. These are exactly the alternatives needed for
the comparison with a nonzero temperature gradient.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree

open scoped Classical
variable {F D : Type} [Field F] [CommRing D] {N : ℕ}

namespace Digit
variable (p : Digit D F N) (x w : D) (y z : ℕ → F)

def mix (N : ℕ) (y z : ℕ → F) (j : ℕ) : F :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
    if a+b=j then y a * z b else 0

def fault (j a b : ℕ) : D :=
  if a+b<j then p.front j (p.part x y a * p.part w z b)
  else if a+b=j then
    p.front j (p.term a (p.delta x y a) * p.part w z b) +
      p.front j (p.term a (y a) * p.term b (p.delta w z b))
  else 0

theorem one_fault {j : ℕ} (hj : j < N) (a b : ℕ) :
    p.front j (p.part x y a * p.part w z b) -
    p.embed (if a+b=j then y a*z b else 0) = p.fault x w y z j a b := by
  unfold fault
  rcases lt_trichotomy (a+b) j with lt|eq|gt
  · rw [ite_eq_left lt,ite_eq_right lt.ne,map_zero,sub_zero]
  · rw [ite_eq_right (not_lt_of_ge eq.ge),ite_eq_left eq,ite_eq_left eq]
    unfold part term
    rw [add_mul,mul_add,map_add,map_add,p.lead hj eq]
    abel
  · rw [ite_eq_right gt.ne',map_zero,sub_zero,ite_eq_right gt.not_gt,ite_eq_right gt.ne']
    unfold part term
    simp only [add_mul,mul_add,map_add,p.high hj gt,add_zero]

theorem carry {j : ℕ} (hj : j < N) :
    p.residual (x*w) (mix N y z) j =
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, p.fault x w y z j a b := by
  have hm : x*w = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      p.part x y a * p.part w z b := by
    simp only [← Finset.mul_sum,← Finset.sum_mul,← p.full]
  unfold residual mix
  rw [hm]
  simp only [map_sum,← Finset.sum_sub_distrib,p.one_fault x w y z hj]

def readDigit (x : D) := p.delta x (fun _ => 0)

theorem read_all (x : D) :
    x = ∑ a ∈ Finset.range N, p.term a (p.readDigit x a) := by
  simpa [part,readDigit,term,p.lift_zero] using p.full x (fun _ => 0)

theorem read_front (x : D) {j : ℕ} (hj : j < N) :
    p.residual x (p.readDigit x) j =
      ∑ a ∈ Finset.range j, p.front j (p.term a (p.readDigit x a)) := by
  have h := p.delta_eq x (fun _ => 0) hj
  simp only [residual,part,term,p.lift_zero,map_zero,mul_zero,zero_add,sub_zero] at h
  unfold residual readDigit term
  rw [h]
  abel

#print axioms carry
end Digit
end ErdosWoods.Comparison.Orders.Tree
