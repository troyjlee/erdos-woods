import LocalAxes

/-!
# The integral initial mark in its flag frame

The determinant of the split matrix is a unit, as is that of the
chosen basis. Consequently the longitudinal coefficient of the flag
and the multiplier of its transverse coordinate are both units.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.FlagBasis
open OAI.NumberTheory.Beal
open Local
variable {p : ℕ} [Fact p.Prime] {z w u : PadicAlgCl p} {F : FlagBasis (PadicAlgCl p)}

structure Usable (F : FlagBasis (PadicAlgCl p)) (z w : PadicAlgCl p) : Prop where
  fits : F.Fits z w
  integral : F.IntegralJet
  root : JExact z 0 (-delta p)
  unity : JExact w 0 (-delta p)
  det : VExact p (z-z⁻¹) 0

namespace Usable

private theorem closed {a b : PadicAlgCl p} (ha : JBound a 0 (-delta p))
    (hb : JBound b 0 (-delta p)) : JBound (a*b) 0 (-delta p) := by
  simpa using ha.mul hb

variable (h : F.Usable z w)
include h

theorem axial : JBound (F.along (flag z w)) 0 (-delta p) := by
  have one : JBound (1:PadicAlgCl p) 0 (-delta p) :=
    JExact.one.bound.mono le_rfl (neg_nonpos.mpr (delta_range _).1)
  have hi : JBound z⁻¹ 0 (-delta p) := by simpa using h.root.inv.bound
  exact (closed (h.unity.bound.add one) h.integral.d).sub
    (closed ((closed h.unity.bound h.root.bound).add (closed one hi)) h.integral.c)

theorem multiplier : JBound (F.a*z-F.b) 0 (-delta p) :=
  (closed h.integral.a h.root.bound).sub h.integral.b

theorem units :
    JExact (F.along (flag z w)) 0 (-delta p) ∧ JExact (F.a*z-F.b) 0 (-delta p) := by
  have l := h.axial.val
  have r := h.multiplier.val
  have e := h.det
  rw [← h.fits.product,VExact,norm_mul,neg_zero,Real.rpow_zero] at e
  rw [VBound,neg_zero,Real.rpow_zero] at l r
  refine ⟨h.axial.exact (b:=0) ?_,h.multiplier.exact (b:=0) ?_⟩
  · rw [VExact,neg_zero,Real.rpow_zero]
    exact le_antisymm l (e ▸ mul_le_of_le_one_right (norm_nonneg _) r)
  rw [VExact,neg_zero,Real.rpow_zero]
  exact le_antisymm r (e ▸ mul_le_of_le_one_left (norm_nonneg _) l)

theorem initial_across {c : ℝ} (hu : JExact (u-1) c (c-1)) :
    JExact (F.across (row z (u*w) 1)) c (c-1) := by
  rw [h.fits.across_split,show u*w-w*1 = (u-1)*w by ring,mul_assoc]
  have hm : JExact (w*(F.a*z-F.b)) 0 (-delta p) := by simpa using h.unity.mul h.units.2
  have hh := hu.mul hm
  rw [add_zero,zero_add,min_eq_right (by linarith [(delta_range p).2] : c-1 ≤ c + -delta p)] at hh
  exact hh

theorem initial_along {c : ℝ} (hc : 1 ≤ c) (hu : JExact (u-1) c (c-1)) :
    JExact (F.along (row z (u*w) 1)) 0 (-delta p) := by
  rw [F.along_split z w,one_mul,show u*w-w*1 = (u-1)*w by ring,mul_assoc]
  have hm := closed h.unity.bound (h.integral.d.sub (closed h.integral.c h.root.bound))
  have hh : JBound ((u-1)*(w*(F.d-F.c*z))) c (c-1) := by
    have k := hu.bound.mul hm
    rw [add_zero,zero_add,min_eq_right (by linarith [(delta_range p).2] : c-1 ≤ c + -delta p)] at k
    exact k
  have H := h.units.1.add_of_lt hh (by linarith)
  rw [min_eq_left (by linarith [(delta_range p).1] : -delta p ≤ c-1)] at H
  exact H

theorem initial_contact {e : ℝ} (he : 0 < e) (hu : VBound p (u-1) e) :
    VExact p (F.along (row z (u*w) 1)) 0 ∧ VBound p (F.across (row z (u*w) 1)) e := by
  rw [F.along_split z w,one_mul,h.fits.across_split,show u*w-w*1 = (u-1)*w by ring]
  have hm := (h.integral.d.sub (closed h.integral.c h.root.bound)).val
  have k := hu.mul h.unity.bound.val
  rw [add_zero] at k
  refine ⟨h.units.1.val.add_of_lt (k.mul hm) (by linarith),?_⟩
  simpa using k.mul h.multiplier.val

#print axioms initial_along
#print axioms initial_across
end Usable
end ErdosWoods.Comparison.Orders.FlagBasis
