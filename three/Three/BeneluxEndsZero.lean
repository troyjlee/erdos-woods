import Three.BeneluxEndsPolynomials
import Three.BeneluxEndsCeiling

/-!
# Nonvanishing in the paired tenth-power test

If cn vanishes, bn is an integer multiple of 281 Q. Positivity first
gives Z < 100s. Two sign tests on cn then confine Z/s to (2.17, 2.2),
where bn lies strictly between the multiples 36 and 37. For the upper
bound on Z/s we use that (5Z−11s)(100s−Z) is nonnegative on [2.2, 100].
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

set_option maxHeartbeats 2000000 in
private theorem certificates {Z s : ℤ} (high : 1000000≤Z) (lo : 20000<s) :
    0 < bn Z s ∧
    0 < 281*Q Z s - bn Z s - 250*s^2*Z*(Z-100*s) ∧
    0 < cn Z s - (77060*s*Z+103*s^2)*(217*s-100*Z) ∧
    0 < -cn Z s - (900*Z*(100*s-Z)+1440000*s*Z+2048*s^2)*(5*Z-11*s) ∧
    0 < bn Z s - 36*281*Q Z s - 2030*s^2*Z*(11*s-5*Z) ∧
    0 < 10*(37*281*Q Z s - bn Z s) - 1038*s^2*Z*(100*Z-217*s) := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le lo.le
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le high
  unfold Q cn bn
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

theorem nonzero {Z s H : ℤ} (high : 1000000≤Z) (lo : 20000<s)
    (e : H*Q Z s=hn Z s) : cn Z s ≠ 0 := by
  intro h
  have zp : 0<Z := by omega
  have sp : 0<s := by omega
  have qp : 0<Q Z s := by
    have : 0<Z-1 := by omega
    unfold Q
    positivity
  have b : (-H)*281*Q Z s = bn Z s := by linarith only [subtract Z s,e,h]
  obtain ⟨pos,far,left,right,low,up⟩ := certificates high lo
  have hn : 1≤ -H := by
    have := pos_of_mul_pos_left (b.trans_gt pos) qp.le
    omega
  have small : Z<100*s := by
    by_contra! g
    have aux : 0≤250*s^2*Z*(Z-100*s) := by
      have := sub_nonneg.mpr g
      positivity
    linarith only [aux,far,b,mul_le_mul_of_nonneg_right hn qp.le]
  have l : 217*s<100*Z := by
    by_contra! g
    have aux : 0≤(77060*s*Z+103*s^2)*(217*s-100*Z) := by
      have := sub_nonneg.mpr g
      positivity
    linarith only [aux,left,h]
  have r : 5*Z<11*s := by
    by_contra! g
    have aux : 0≤(900*Z*(100*s-Z)+1440000*s*Z+2048*s^2)*(5*Z-11*s) := by
      have := sub_nonneg.mpr g
      have := sub_pos.mpr small
      positivity
    linarith only [aux,right,h]
  rcases le_or_gt (-H) 36 with i|i
  · have aux : 0≤2030*s^2*Z*(11*s-5*Z) := by
      have := sub_pos.mpr r
      positivity
    linarith only [aux,low,b,mul_le_mul_of_nonneg_right i qp.le]
  have aux : 0≤1038*s^2*Z*(100*Z-217*s) := by
    have := sub_pos.mpr l
    positivity
  linarith only [aux,up,b,mul_le_mul_of_nonneg_right (show 37≤ -H by omega) qp.le]

#print axioms nonzero
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
