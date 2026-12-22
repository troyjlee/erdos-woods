import SpectralSourceGap

/-!
# Archimedean bound for the complete scalar source

Each of two comparisons and two separate sinks uses one copy
of the same exterior bound. No cost is charged for pairs within
the core, even if the chosen automorphism varies by side.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)

private theorem add_costs {u v t x y a b p q i j r s h : ℝ}
    (h₁ : u + v = x + a + p) (h₂ : x + t = y + b + q)
    (hp : p ≤ h) (hq : q ≤ h) (ha : a + i ≤ r + h) (hb : b + j ≤ s + h) :
    u + (v + i) + (t + j) ≤ y + (r + s) + 4*h := by
  linear_combination h₁ + h₂ + hp + hq + ha + hb

variable [Fintype X] [Fintype ι] (c : X → X → ℝ)
variable (E) in
theorem produce_cost (h : R.Edges c) :
    (R.produce E).inputs (Cost.form c) ≤
      tally R.wanted (Cost.form c) + (R.produce E).outputs (Cost.form c) + 4*overhead c P := by
  have h₁ := Cost.compare c (full (P:=P)) R.high
  have h₂ := Cost.compare c R.coreLine R.marked
  rw [R.large_first] at h₁
  rw [R.small_second,R.large_second] at h₂
  have ha := pay E c R.first fun x _ y _ _ => R.first_align x y
  have hb := pay E c R.second fun x hx y hy e => R.second_align (h x hx y hy e)
  rw [sink_inputs] at ha hb
  rw [produce_inputs,produce_outputs]
  exact add_costs h₁ h₂ (price_le c (R.first_gap c)) (price_le c (R.second_gap c h)) ha hb

#print axioms produce_cost
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
