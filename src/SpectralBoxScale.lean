import SpectralAxisFee

/-!
# Scaling the two rectangle costs at a dyadic leaf
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade.Axis
open Real OAI.NumberTheory.Beal Trace Radicals
variable (I J : Band) {c : ℝ} (hc : 0 < c)

theorem mode_box (k : Null.Mode) :
    box (Null.kernel k) I J = box directAt I J + k.sign * box reflectAt I J := by
  simp only [box,rect,Null.kernel,directAt,reflectAt]
  ring

theorem mode_scale (k : Null.Mode) :
    box (Null.kernel k) (I.scale c hc) (J.scale c hc) =
      box (Null.kernel k) I J / c := by
  simp only [box,Band.lo_scale,Band.hi_scale,mul_inv,Null.rect_scale k (inv_pos.mpr hc)]
  rw [div_eq_inv_mul]

theorem both_scale :
    box directAt (I.scale c hc) (J.scale c hc) = box directAt I J / c ∧
    box reflectAt (I.scale c hc) (J.scale c hc) = box reflectAt I J / c := by
  have h₁ := mode_scale I J hc .principal
  have h₂ := mode_scale I J hc .twisted
  simp only [mode_box,Null.Mode.sign,one_mul,neg_mul,add_div,neg_div] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

#print axioms both_scale
end ErdosWoods.Comparison.Orders.Cascade.Axis
