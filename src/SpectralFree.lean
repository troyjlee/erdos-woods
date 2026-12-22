import SpectralTickets

/-!
# Cost-free comparisons that separate components

If the two input orders compare in a consistent direction on each
component, taking minima and maxima preserves their total quadratic
cost. Both choices of the continuing output are allowed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n k : ℕ} {u v : ℝ}
  {A : Scene E X α} {B : Scene E X β} {C : Scene E X γ}

def ClosedUnder (c : X → X → ℝ) (S : Set X) :=
  ∀ x y, c x y + c y x ≠ 0 → (x ∈ S ↔ y ∈ S)

def Separated (S : Set X) (a b : X → ι → ℕ) :=
  (∀ x ∈ S, ∀ i, a x i ≤ b x i) ∧ (∀ x ∉ S, ∀ i, b x i ≤ a x i)

omit [Fintype X] in
theorem ClosedUnder.compl {S : Set X} (h : ClosedUnder c S) : ClosedUnder c Sᶜ :=
  fun x y e => not_congr (h x y e)

variable {S : Set X} {a b : X → ι → ℕ} {up : Bool}

theorem Separated.free (h : ClosedUnder c S) (he : Separated S a b) : Cost.price c a b = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hh : c x y + c y x = 0
  · rw [hh,zero_mul]
  by_cases hx : x ∈ S
  · simp [Cost.gap,Nat.sub_eq_zero_of_le (he.1 x hx i)]
  · have hy := mt (h x y hh).mpr hx
    simp [Cost.gap,Nat.sub_eq_zero_of_le (he.2 y hy i)]

theorem kept_add (up : Bool) (hc : Cost.price c a b = 0) :
    tally a (Cost.form c) + tally b (Cost.form c) =
    tally (kept a b up) (Cost.form c) + tally (leftOver a b up) (Cost.form c) := by
  rw [Cost.compare,hc,add_zero]
  cases up
  · rfl
  · rw [add_comm]; rfl

private theorem balance {a b x y i j r s u v : ℝ}
    (h : i ≤ b + r + u) (g : y + j ≤ s + v) (hc : a + b = x + y) :
    a + (i + j) ≤ x + (r + s) + (u + v) := by
  linear_combination h + g + hc

theorem Ticket.combine {F : Recipe (blank E X) (packets E b)}
    {G : Recipe (packets E (leftOver a b up)) (blank E X)}
    (h : Ticket P c F n u) (g : Ticket P c G k v) (hc : Cost.price c a b = 0) :
    Ticket P c (Comparator.combine a b F G) (n+k+1) (u+v) where
  inputs f p hp he := by
    rw [Comparator.inputs,Nat.cast_add,Nat.cast_one,Nat.cast_add,add_mul,add_mul,one_mul]
    exact (add_le_add (h.inputs f p hp he) (g.inputs f p hp he)).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp))
  full := by
    rw [Comparator.inputs,Nat.cast_add,Nat.cast_one,Nat.cast_add,add_mul,add_mul,one_mul]
    exact (add_le_add h.full g.full).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  outputs f p hp he := by
    rw [Comparator.outputs,Nat.cast_add,Nat.cast_one,Nat.cast_add,add_mul,add_mul,one_mul]
    exact (add_le_add (h.outputs f p hp he) (g.outputs f p hp he)).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp))
  absolute w := by
    rw [pow_succ,pow_add,mul_assoc,mul_comm _ (2:ℝ)]
    exact Comparator.bound _ _ _ _ (h.absolute w) (g.absolute w)
  arch := by
    rw [Comparator.inputs,Comparator.outputs]
    have hv := h.arch
    have hu := g.arch
    simp only [tally_blank,zero_add,packets] at hv hu
    change tally a _ + _ ≤ tally (kept a b up) _ + _ + _
    exact balance hv hu (kept_add up hc)

#print axioms Ticket.combine
end ErdosWoods.Comparison.Orders.Filtration
