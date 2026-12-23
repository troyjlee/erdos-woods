import Three.Rule.Apply
import Three.Volume.Calibration

/-!
# Gaussian volume of the 22-coordinate box

There are thirteen depth-zero coordinates and nine depth-one coordinates.
Splitting the product first avoids reducing the abstract Fintype of the
projected chart.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140 w357961
open Ambient

private def components : (Axis ⊕ {i : Axis // depth i = 2}) ≃ G.w036615 depth where
  toFun := Sum.elim Ambient.fst (fun i => Ambient.snd i.1 i.2)
  invFun := fun
    | ⟨(i,0),_⟩ => .inl i
    | ⟨(i,_+1),h⟩ => .inr ⟨i, by simp only at h; have := depth_le i; omega⟩
  left_inv := by rintro (i | ⟨i,h⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨i,_|j⟩,h⟩
    · rfl
    · change j+1 < depth i at h
      have : j = 0 := by have := depth_le i; omega
      subst j
      rfl

private theorem long_count : Fintype.card {i : Axis // depth i = 2} = 9 := by decide +kernel

theorem coordinate_count : Fintype.card (G.w036615 depth) = 22 := by
  rw [← Fintype.card_congr components, Fintype.card_sum, long_count, Rule.axis_card]

theorem coordinate_prod (f : ℕ → ℝ) :
    (∏ j : G.w036615 depth, f j.1.2) = (f 0)^13*(f 1)^9 := by
  rw [← Equiv.prod_comp components, Fintype.prod_sum_type]
  change (∏ _ : Axis, f 0) * (∏ _ : {i : Axis // depth i = 2}, f 1) = _
  rw [Finset.prod_const,Finset.prod_const,Finset.card_univ,Finset.card_univ,long_count,Rule.axis_card]

def box (A d : ℝ) : ℝ :=
  ∏ j : G.w036615 depth, Real.exp (-A^2/(2*((j.1.2:ℝ)+1))) * d^2/(8*((j.1.2:ℝ)+1))

theorem box_eq (A d : ℝ) :
    box A d = Real.exp (-35*A^2/4)*(d^2/8)^22/2^9 := by
  let f : ℕ → ℝ := fun j => Real.exp (-A^2/(2*((j:ℝ)+1))) * d^2/(8*((j:ℝ)+1))
  change (∏ j : G.w036615 depth, f j.1.2) = _
  rw [coordinate_prod]
  simp only [f,Nat.cast_zero,Nat.cast_one,zero_add,mul_one,div_pow,mul_pow,← Real.exp_nat_mul]
  rw [show -35*A^2/4 = 13 * (-A^2/2) + 9 * (-A^2/(2*(1+1))) by ring,Real.exp_add]
  push_cast
  ring

end ErdosWoods.Three.Volume
