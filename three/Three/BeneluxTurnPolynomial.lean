import Three.BeneluxLastClash

/-!
# Separating the smaller endpoint gcd

Let j be the larger of 6 and the smaller of the two endpoint gcds.
They are distinct and their product is at most (A−25)/2. Hence
2j(j+1)+25 ≤ A. This extra linear term matters near the minimum.
-/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

private theorem polynomial {j : ℤ} (jp : 6≤j) :
    5*17*2^32*j^21 < 64*(2*j*(j+1)+25)^11*(21*j-28)^2 := by
  let r := j-6
  have rp : 0≤r := by unfold r;omega
  rw [show j=r+6 by unfold r;ring]
  apply sub_pos.mp
  ring_nf
  positivity

theorem endpoint_size {A X V f j : ℤ} (ap : 129≤A) (jp : 6≤j) (small : 2*j*(j+1)+25≤A)
    (fp : 7500<f) (sq : 1024^2*A<(f+4096)^2) (ht : A^6*(f-8)<8388608*X^2)
    (low : 4*X^4≤(A+8)*V) (vp : 0<V) : 5*j^21<4*V := by
  have pa : 0<A := by omega
  have lb : 64*(21*j-28) < f-8 := by
    by_contra! bad
    have h : (1344*j+2312)^2 ≤ 1024^2*(2*j*(j+1)+25) := by
      linarith only [sq_nonneg (j-7),sq_nonneg (j-8)]
    linarith only [h,sq,small,pow_le_pow_left₀ (by omega : 0≤f+4096)
      (show f+4096≤1344*j+2312 by omega) 2]
  have p : A^6*(21*j-28)<131072*X^2 := by
    linarith only [ht,mul_lt_mul_of_pos_left lb (show 0<A^6 by positivity)]
  have g : A^11*(21*j-28)^2 < 17*2^28*V := by
    apply lt_of_mul_lt_mul_left _ pa.le
    have h := pow_lt_pow_left₀ p (mul_nonneg (by positivity) (by omega)) (by decide : 2≠0)
    linarith only [h,low,mul_le_mul_of_nonneg_right (show 16*(A+8)≤17*A by omega) vp.le]
  have q := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by nlinarith : 0≤2*j*(j+1)+25) small 11)
    (sq_nonneg (21*j-28))
  linarith only [polynomial jp,g,q]

#print axioms endpoint_size
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
