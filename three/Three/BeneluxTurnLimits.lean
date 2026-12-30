import Three.BeneluxTurnHeight

/-! # Power estimates from the seventh remainder -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

theorem thirteenth {A X f : ℤ} (ap : 129≤A) (fp : 7500<f)
    (sq : 1024^2*A<(f+4096)^2) (ht : A^6*(f-8)<8388608*X^2) :
    A^13<2^28*X^4 := by
  have pa : 0<A := by omega
  have b : 1024^2*A<4*(f-8)^2 := by
    linarith only [sq,pow_le_pow_left₀ (by omega : 0≤f+4096)
      (show f+4096≤2*(f-8) by omega) 2]
  have g := pow_lt_pow_left₀ ht (mul_nonneg (by positivity) (by omega)) (by decide : 2≠0)
  linarith only [g,mul_lt_mul_of_pos_left b (show 0<A^12 by positivity)]

theorem quotient_limits {A X V f : ℤ} (ap : 129≤A) (fp : 7500<f)
    (sq : 1024^2*A<(f+4096)^2) (ht : A^6*(f-8)<8388608*X^2)
    (low : 4*X^4≤(A+8)*V) (vp : 0<V) :
    A^11<580^2*V ∧ (16385≤A → A^11<72^2*V) := by
  have pa : 0<A := by omega
  have height : A^6<1120*X^2 := by
    linarith only [ht,mul_lt_mul_of_pos_left (show 7492<f-8 by omega)
      (show 0<A^6 by positivity),sq_nonneg X]
  have p := mul_le_mul_of_nonneg_right (show 16*(A+8)≤17*A by omega) vp.le
  constructor
  · apply lt_of_mul_lt_mul_left _ pa.le
    have h := pow_lt_pow_left₀ height (by positivity) (by decide : 2≠0)
    linarith only [h,low,p,mul_pos pa vp]
  intro large
  apply lt_of_mul_lt_mul_left _ pa.le
  have b := mul_le_mul_of_nonneg_right large (show 0≤A^12 by positivity)
  linarith only [b,thirteenth ap fp sq ht,low,p,mul_pos pa vp]

#print axioms quotient_limits
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
