import Three.BeneluxMassCenter

/-! # The eighth positive remainder yields a degree-sixteen height bound

The preceding sign argument leaves a nonnegative eighth remainder.
The odd parity of that remainder makes it at least one. This implies
a lower bound linear in A on the seventh remainder.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared Seventh

theorem eighth {A X f g : ℤ} (ap : 129≤A) (res : A%8=1) (fp : 7500<f)
    (gp : 0<g) (og : g%2=1) (cross : Crossing A f g) (gu : g<8*f+32768)
    (law : A*(f*g+16777216)=(g-4*f-16384)^2) (ht : (A+7)^6*f<8388608*X^2) :
    (A+8)^8 < 2^31*X^2 := by
  have pa : 0<A := by omega
  have pf : 0<f := by omega
  have old : A^6*(f-8)<8388608*X^2 :=
    lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by omega) (show A≤A+7 by omega) 6)
      (by omega : f-8≤f) (by omega) (by positivity)) ht
  have ghigh := (Seventh.height safe ap res fp gp og cross gu law old).2.1
  let e := (A+8)*g-16*f-131072
  have rel : e*f=(g-16384)^2-16777216*A := by
    unfold e
    linarith only [law]
  have ep : 1≤e := by
    have r : (A+8)*g%2=1 := by rw [Int.mul_emod,og,show (A+8)%2=1 by omega];decide
    by_contra! h
    linarith only [rel,mul_neg_of_neg_of_pos (by unfold e;omega : e<0) pf,ghigh]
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
  have al : A+20000≤16*g := by
    apply le_of_mul_le_mul_right _ gp
    linarith only [a,gg,rel,ap,mul_le_mul_of_nonneg_right ep pf.le]
  have q : A*(A+500)<256*f := by
    have a' : A*(g-1024)<16*f := by linarith only [a,ap]
    linarith only [mul_le_mul_of_nonneg_left al pa.le,a',pa]
  have pol : (A+8)^8 < (A+7)^6*A*(A+500) := by
    let u := A-129
    have up : 0≤u := by unfold u;omega
    rw [show A=u+129 by unfold u;ring]
    apply sub_pos.mp
    ring_nf
    positivity
  linarith only [pol,ht,mul_lt_mul_of_pos_left q (show 0<(A+7)^6 by positivity)]

#print axioms eighth
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
