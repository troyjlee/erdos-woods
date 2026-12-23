import P.M40786

/-!
# Fixed scales for length-two residue approximation

These are the numerical hypotheses in §9 of justin,
*An explicit height threshold for the three-term Erdős–Woods problem*,
Hexagon 2612.05329v1. We keep Project 11's residue approximation
conclusion (`w370106`) including its choice of good prime sets.
Only the powers in the input and the two height allowances change.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701

structure Sizes (J t : ℝ) : Prop where
  pos : 0 < t
  large : 18000 ≤ Real.log t
  height : t ^ 1141 ≤ J
  window : 2 * 10 ^ 144 * (2 * Real.log J + 4) ^ 72 ≤ t
  distance : 5 * (2 * Real.log J + 4) ^ 2 ≤ √t

/-- The length-two specialization of the approximation statement. -/
abbrev Result {A : v746865} (d : v622112 A) (J t : ℝ) : Prop :=
  w181769.w370106 d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) 2 10 2 190 1141 J t

namespace Sizes

variable {J t : ℝ} (h : Sizes J t)
include h

theorem huge : (10 : ℝ) ^ 100 ≤ t := by
  apply (Real.log_le_log_iff (by positivity) h.pos).mp
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [h.large, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem one : 1 ≤ t := le_trans (by norm_num) h.huge

theorem tJ : t ≤ J := (le_self_pow₀ h.one (by decide : 1141 ≠ 0)).trans h.height

theorem Jpos : 0 < J := h.pos.trans_le h.tJ

theorem logJ : Real.log J ≤ t := by
  have p := Real.log_nonneg (h.one.trans h.tJ)
  have l := Real.sqrt_le_iff.mpr
    ⟨h.pos.le,by simpa only [sq] using le_mul_of_one_le_right h.pos.le h.one⟩
  nlinarith only [h.distance.trans l,p,sq_nonneg (Real.log J)]

end Sizes
end ErdosWoods.Three.Residue
