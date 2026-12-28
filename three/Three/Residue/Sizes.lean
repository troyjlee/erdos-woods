import Three.Residue.HeightLaw

/-!
# Fixed scales for length-two residue approximation

The reference specialization C = 1141 is the numerical hypothesis in §9 of justin,
*An explicit height threshold for the three-term Erdős–Woods problem*,
Hexagon 2612.05329v1. We keep Project 11's residue approximation
conclusion (`w370106`) including its choice of good prime sets.
Here the relative height loss falls from 3/√t to 100/t.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701

structure SizesAt (C : ℕ) (J t : ℝ) : Prop where
  pos : 0 < t
  large : 1000 ≤ Real.log t
  height : t ^ C ≤ J
  window : 2 * 10 ^ 144 * (2 * Real.log J + 4) ^ 72 ≤ t
  distance : 5 * (2 * Real.log J + 4) ^ 2 ≤ √t

abbrev Sonata := SizesAt 99

/-- We keep the terminal logarithmic factor in the interpolation allowance. -/
structure Scaled (J t : ℝ) : Prop where
  base : Sonata J t
  allowance : t^99 * (32 * 10^119 * (2 * Real.log J + 4)^60) ≤ J
abbrev Quaver := SizesAt 125
abbrev Rondo := SizesAt 124
abbrev Partita := SizesAt 126
abbrev Oratorio := SizesAt 138
abbrev Minuet := SizesAt 149
abbrev Lyric := SizesAt 150
abbrev Jade := SizesAt 151
abbrev Iris := SizesAt 153
abbrev Harp := SizesAt 155
abbrev Gale := SizesAt 168
abbrev Flight := SizesAt 183
abbrev Echo := SizesAt 215
abbrev Dune := SizesAt 248
abbrev Crest := SizesAt 276
abbrev Flat := SizesAt 306
abbrev Packed := SizesAt 520
abbrev Balanced := SizesAt 536
abbrev Swift := SizesAt 736
abbrev Brief := SizesAt 856
abbrev Compact := SizesAt 971

/-- The length-two specialization of the approximation statement. -/
abbrev ResultLevel {A : v746865} (d : v622112 A) (b C : ℕ) (J t : ℝ) : Prop :=
  w181769.TightResidues d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) 2 10 2 b C J t

abbrev SoloLevel {A : v746865} (d : v622112 A) (b C : ℕ) (J t : ℝ) : Prop :=
  w181769.SingleResidues d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) 2 10 2 b C J t

abbrev ResultAt {A : v746865} (d : v622112 A) := ResultLevel d 190

abbrev Result {A : v746865} (d : v622112 A) := ResultAt d 1141

namespace SizesAt

variable {C : ℕ} {J t : ℝ} (h : SizesAt C J t)
include h

theorem huge : (10 : ℝ) ^ 100 ≤ t := by
  apply (Real.log_le_log_iff (by positivity) h.pos).mp
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith only [h.large, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem one : 1 ≤ t := le_trans (by norm_num) h.huge

theorem lower {D : ℕ} (hd : D ≤ C) : SizesAt D J t :=
  ⟨h.pos,h.large,(pow_le_pow_right₀ h.one hd).trans h.height,h.window,h.distance⟩

variable [NeZero C]

theorem tJ : t ≤ J := (le_self_pow₀ h.one (NeZero.ne C)).trans h.height

theorem Jpos : 0 < J := h.pos.trans_le h.tJ

theorem twice_logJ : 2 * Real.log J ≤ t := by
  have p := Real.log_nonneg (h.one.trans h.tJ)
  have l := Real.sqrt_le_iff.mpr
    ⟨h.pos.le,by simpa only [sq] using le_mul_of_one_le_right h.pos.le h.one⟩
  nlinarith only [h.distance.trans l,p,sq_nonneg (Real.log J)]

theorem logJ : Real.log J ≤ t := by linarith only [h.twice_logJ,h.pos]

end SizesAt

/-- The reference numerical hypothesis at exponent 1141. -/
structure Sizes (J t : ℝ) : Prop where
  pos : 0 < t
  large : 18000 ≤ Real.log t
  height : t ^ 1141 ≤ J
  window : 2 * 10 ^ 144 * (2 * Real.log J + 4) ^ 72 ≤ t
  distance : 5 * (2 * Real.log J + 4) ^ 2 ≤ √t

namespace Sizes
variable {J t : ℝ} (h : Sizes J t)
include h

theorem toAt : SizesAt 1141 J t :=
  ⟨h.pos,le_trans (by norm_num) h.large,h.height,h.window,h.distance⟩

theorem huge : (10 : ℝ) ^ 100 ≤ t := h.toAt.huge
theorem one : 1 ≤ t := h.toAt.one
theorem tJ : t ≤ J := h.toAt.tJ
theorem Jpos : 0 < J := h.toAt.Jpos
theorem logJ : Real.log J ≤ t := h.toAt.logJ

end Sizes
end ErdosWoods.Three.Residue
