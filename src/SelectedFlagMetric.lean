import SelectedPacketMetric
import RelativePlace

/-!
# Height of the cleared flag frame

The nearest-root basis at a positive-weight place selects the same
line as the global flag. Even at zero weight the identity basis has
the same line height, corresponding to the root −z⁻².
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

open ErdosWoods.Comparison.Four.Spectral
namespace Radicals
open Selected
variable {E : Type} [Field E] [NumberField E] {q : Ratio} (r : Radicals q.value E)
  (v : FinPlace E)

def archFrame : FlagBasis E :=
  (r.frameAt v).map (r.coeff.val.toRingHom.comp (algebraMap (𝓞 r.coeff) r.coeff))

theorem archFrame_fits (h : 0 < rate q v.resPrime.val) :
    (r.archFrame v).Fits r.z (r.nearest v) := by
  let f := r.coeff.val.toRingHom.comp (algebraMap (𝓞 r.coeff) r.coeff)
  have e : f r.alpha = r.z + r.z⁻¹ := rfl
  have he := r.fits_of_map (r.nearest_pow v) f (RingHom.id E) 1
    (by simpa only [RingHom.id_apply,pow_one] using e)
  rw [archFrame,frameAt,ite_eq_left h]
  simpa only [RingHom.id_apply,pow_one] using he

theorem archFrame_zero (h : ¬ 0 < rate q v.resPrime.val) :
    (r.archFrame v).Fits r.z (-(r.z⁻¹)^2) := by
  have hz := r.prim.ne_zero (by decide)
  rw [archFrame,frameAt,ite_eq_right h]
  simp [FlagBasis.Fits,FlagBasis.map,FlagBasis.identity]
  field_simp
  ring

theorem archFrame_height :
    height r.z ((r.archFrame v).direct 0) = log 2/2 := by
  obtain ⟨w,hw,hf⟩ : ∃ w : E, w^12 = 1 ∧ (r.archFrame v).Fits r.z w := by
    by_cases h : 0 < rate q v.resPrime.val
    · exact ⟨_,r.nearest_pow v,r.archFrame_fits v h⟩
    refine ⟨_,?_,r.archFrame_zero v h⟩
    rw [Even.neg_pow (by decide : Even 12),← pow_mul,Nat.mul_comm,pow_mul,inv_pow,
      r.prim.pow_eq_one,inv_one,one_pow]
  have ha : aligned (flag r.z w) ((r.archFrame v).direct 0) := by
    simp only [aligned,flag,row,one_mul,FlagBasis.direct,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    exact (mul_comm _ _).trans (hf.symm.trans (mul_comm _ _))
  have hn : (r.archFrame v).direct 0 ≠ 0 := by
    intro h
    have e := (r.archFrame v).det_direct
    rw [det_fin_two,h,Pi.zero_apply,Pi.zero_apply,zero_mul,zero_mul,sub_zero] at e
    exact zero_ne_one e
  exact (height_aligned r.signed_det (r.nonzero w 1 (Or.inr one_ne_zero)) hn ha).trans
    (r.flag_height hw)

theorem archFrame_centered (n : ℕ) (a b : ℝ) :
    centered r.z (r.archFrame v).direct n a b = J n * a * (log 2 / 2) := by
  unfold centered
  rw [r.rowPrice_centered (by rw [FlagBasis.det_direct];exact one_ne_zero),r.archFrame_height]

end Radicals
end ErdosWoods.Comparison.Orders
