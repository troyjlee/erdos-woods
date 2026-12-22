import SelectedIntegral

/-!
# Cancellation of the finite part of the mark height

Moving the common valuation to the local side cancels the actual finite
height. The remaining term is the pole allowance. By the product formula
this is exactly (i+k/12) log b for a single mark.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

namespace Selected
variable (E : Type*) [Field E] [NumberField E]

theorem denominator_sum (b : ℕ) :
    ∑ᶠ v : FinPlace E, v.place.weight * (-log (v.abv (b:E))) = log b := by
  have h := Place.product_formula (b:E)
  rw [Place.finsum_split (scalar_support (b:E))] at h
  change (∑ w : InfinitePlace E, (Place.inf w).weight * log (w (b:E))) +
    (∑ᶠ v : FinPlace E, v.place.weight * log (v.abv (b:E))) = 0 at h
  simp_rw [InfinitePlace.map_natCast] at h
  rw [← sum_mul,Place.sum_weight_inf,one_mul] at h
  simp_rw [mul_neg]
  rw [finsum_neg_distrib]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem pole_sum (q : Ratio) (x : Slot) :
    ∑ᶠ v : FinPlace E, v.place.weight * pole q v x =
      ((x.i:ℝ)+x.k/12)*log q.b := by
  rw [← denominator_sum E q.b,mul_finsum]
  apply finsum_congr
  intro v
  exact mul_left_comm _ _ _

theorem integral_constant (s : Size) (f : Slot → ℝ) :
    s.integrate (fun x _ => f x) =
      ∑ b, ∑ x ∈ slots s b, (x.mass s:ℝ) * f x := by
  rw [combine,Size.integrate]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun x hx => (Slot.integrate_const hx _).trans (mul_comm _ _)

end Selected

namespace Radicals
open Selected
variable {q : Ratio} {E : Type*} [Field E] [NumberField E] (r : Radicals q.value E)
    {s : Size} {x : Slot}

theorem common_sum (x : Slot) :
    ∑ᶠ v : FinPlace E, v.place.weight * r.common v x =
      ((x.i:ℝ)+x.k/12)*log q.b - finiteHeight (r.mark x) := by
  have hp : Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * pole q v x) :=
    (pole_support (E:=E) q x).mul_right (fun v : FinPlace E => v.place.weight)
  simp_rw [common,mul_sub]
  rw [finsum_sub_distrib hp (finiteTerms _),pole_sum]
  rfl

theorem mark_cost (A : Finset (FinPlace E)) (hq : q.Primitive)
    (small : 2^s.cut*q.a ≤ q.b) (hx : x ∈ s.slots) :
    height (r.z^x.k) (r.mark x) + (∑ v ∈ A, v.place.weight * r.common v x) ≤
      ((x.i:ℝ)+x.k/12)*log q.b + log (x.archSq s)/2 := by
  have h := r.common_sum_bound A hx hq small
  rw [r.common_sum] at h
  rw [height]
  linarith only [r.mark_archHeight hq small hx,h]

def markHeight (s : Size) (b : Bool) : ℝ :=
  ∑ x ∈ slots s b, (x.mass s:ℝ) * height (r.z^x.k) (r.mark x)

def movement (s : Size) (v : FinPlace E) : ℝ :=
  s.integrate (fun x _ => r.common v x)

theorem movement_eq (s : Size) (v : FinPlace E) :
    r.movement s v = ∑ b, ∑ x ∈ slots s b, (x.mass s:ℝ) * r.common v x :=
  integral_constant s (r.common v)

theorem movement_sum (s : Size) (A : Finset (FinPlace E)) :
    ∑ v ∈ A, v.place.weight * r.movement s v =
      ∑ b, ∑ x ∈ slots s b, (x.mass s:ℝ) * (∑ v ∈ A, v.place.weight * r.common v x) := by
  simp_rw [movement_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  exact mul_left_comm _ _ _

theorem selected_cost (A : Finset (FinPlace E)) (hq : q.Primitive)
    (small : 2^s.cut*q.a ≤ q.b) :
    (∑ b, r.markHeight s b) + (∑ v ∈ A, v.place.weight * r.movement s v) ≤
      (denominator s:ℝ)*log q.b + arch s := by
  rw [r.movement_sum]
  unfold markHeight
  calc
    _ ≤ ∑ b, ∑ x ∈ slots s b, (x.mass s:ℝ) *
        (((x.i:ℝ)+x.k/12)*log q.b + log (x.archSq s)/2) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro b _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      have hm := (mem_slots.mp hx).1
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (r.mark_cost A hq small hm)
        (by exact_mod_cast (Slot.mass_pos hm).le)
    _ = _ := by
      rw [Selected.combine,denominator,arch,rat_sum,← List.sum_map_mul_right,
        ← List.sum_map_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      push_cast
      ring

end Radicals
#print axioms Radicals.selected_cost
end ErdosWoods.Comparison.Orders
