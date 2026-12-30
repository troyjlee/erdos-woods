import Three.BeneluxSeventhLimit

/-! # Sharp degree-fifteen bound

Keeping A + 7 through six steps leaves a small deficit at the end.
The negative shift by 16384 in the seventh square more than covers it.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh

theorem tight_height (safe : Safe) {A X f g : ℤ}
    (ap : 129≤A) (res : A%8=1) (fp : 7500<f)
    (gp : 0<g) (og : g%2=1) (cross : Crossing A f g) (gu : g<8*f+32768)
    (law : A*(f*g+16777216)=(g-4*f-16384)^2) (ht : (A+7)^6*f<8388608*X^2) :
    (A+8)^15<2^30*X^4 := by
  have pa : 0<A := by omega
  have pf : 0<f := by omega
  have old : A^6*(f-8)<8388608*X^2 :=
    lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by omega) (show A≤A+7 by omega) 6)
      (by omega : f-8≤f) (by omega) (by positivity)) ht
  have ghigh := (height safe ap res fp gp og cross gu law old).2.1
  have m : (g-4*f-16384)^2 ≤ (4*f+16384)^2 := by
    nlinarith only [mul_nonneg gp.le (sub_nonneg.mpr gu.le)]
  have a : A*g < 16*f+131072 := by
    apply lt_of_mul_lt_mul_left _ pf.le
    linarith only [m,law,ap]
  have gg : 60000<g := by
    by_contra! bad
    have h : (g-16384)^2 ≤ (60000-16384)^2 := by
      nlinarith only [mul_nonneg (show 0≤60000-g by omega) (show 0≤60000+g-32768 by omega)]
    linarith only [ap,h,ghigh]
  have improved : 2^24*(A+64) ≤ (g-1024)^2 := by linarith only [gg,ghigh]
  have t : (A+7)^6*A*(g-1024)<2^27*X^2 := by
    linarith only [ht,mul_lt_mul_of_pos_left (show A*(g-1024)<16*f by linarith only [a,ap])
      (show 0<(A+7)^6 by positivity)]
  have h := pow_lt_pow_left₀ t (mul_nonneg (by positivity) (by omega)) (by decide : 2≠0)
  have pol : (A+8)^15 < (A+7)^12*A^2*(A+64) := by
    let q := A-129
    have qp : 0≤q := by unfold q;omega
    rw [show A=q+129 by unfold q;ring]
    apply sub_pos.mp
    ring_nf
    positivity
  linarith only [pol,h,
    mul_le_mul_of_nonneg_left improved (show 0≤(A+7)^12*A^2 by positivity)]

#print axioms tight_height
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
