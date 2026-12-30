import Three.BeneluxEightTables

/-! # Eliminating the complementary parameters in the eighth-power equation -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Eight

private theorem small_index {X A j k : ℤ} (high : 1000≤X)
    (ap : 0<A) (cap : 8*A<X^2) (jp : 0<j) (kp : 0<k)
    (sum : j+k=A*(A+8)) (eq : (j*k-16*A^2)*X^2=A^2*(k-4*A))
    (small : j≤15 ∨ k≤15) : False := by
  apply low_bound high ap _ jp kp small sum eq
  by_contra! h
  have d : j*k-16*A^2 ≤ -A := by
    have f : j*k ≤ 15*(j+k) := by
      rcases small with z|z
      · linarith only [mul_le_mul_of_nonneg_right z kp.le,jp]
      linarith only [mul_le_mul_of_nonneg_left z jp.le,kp]
    nlinarith only [f,sum,show 121≤A by omega]
  have tr : A≤240 := by
    by_contra! z
    have t : 2*(j*k-16*A^2) ≤ -A^2 := by
      have f : j*k ≤ 15*(j+k) := by
        rcases small with u|u
        · linarith only [mul_le_mul_of_nonneg_right u kp.le,jp]
        linarith only [mul_le_mul_of_nonneg_left u jp.le,kp]
      nlinarith only [f,sum,z]
    linarith only [eq,mul_le_mul_of_nonneg_right t (sq_nonneg X),
      mul_lt_mul_of_pos_left cap (sq_pos_of_pos ap),mul_pos (sq_pos_of_pos ap) kp]
  have e : X^2<4*A^2 := by
    apply lt_of_mul_lt_mul_left _ ap.le
    linarith only [eq,mul_le_mul_of_nonneg_right d (sq_nonneg X),mul_pos (sq_pos_of_pos ap) kp]
  nlinarith only [high,e,tr,ap]

private theorem sixteen {X A r : ℤ} (high : 1000≤X) (ap : 3≤A)
    (e : A*r=16*X) (eq : (A-2)*(2*A+12-r^2)=8) : False := by
  have lt : 0 < 2*A+12-r^2 := by
    apply pos_of_mul_pos_right _ (by omega : 0≤A-2)
    omega
  have u : A≤10 := by
    nlinarith only [eq,ap,show 1≤2*A+12-r^2 by omega]
  have b : r≤6 := by nlinarith only [u,lt]
  nlinarith only [e,ap,u,b,high]

theorem descent {X A j k r b : ℤ} (high : 1000≤X) (ap : 0<A) (cap : 8*A<X^2)
    (jp : 0<j) (kp : 0<k) (bp : 0<b)
    (sum : j+k=A*(A+8)) (jr : A*r=j*X) (rb : r^2=j+16+2*b)
    (eq : (j*k-16*A^2)*X^2=A^2*(k-4*A)) : False := by
  by_cases h : j≤15 ∨ k≤15
  · exact small_index high ap cap jp kp sum eq h
  have hj : 16≤j := by omega
  have hk : 16≤k := by omega
  have d : 0 < j*k-16*A^2 := by
    have ha : 3≤A := by
      by_contra! z
      nlinarith only [sum,hj,hk,ap,z]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hk),sum,ha]
  have ha : 4≤A := by
    by_contra! z
    have u : k≤17 := by nlinarith only [sum,hj,z,ap]
    have low : 1000000 ≤ (j*k-16*A^2)*X^2 :=
      (show 1000000≤X^2 by nlinarith only [high]).trans
        (le_mul_of_one_le_left (sq_nonneg X) (by omega))
    have ub := mul_le_mul_of_nonneg_left (show k-4*A≤17 by omega) (sq_nonneg A)
    nlinarith only [low,ub,eq,ap,z]
  have er : (j*k-16*A^2)*r^2 = j^2*(k-4*A) := by
    apply mul_left_cancel₀ (show A^2 ≠ 0 by positivity)
    linarith only [congrArg (fun z : ℤ => z*j^2) eq,
      congrArg (fun z : ℤ => z^2*(j*k-16*A^2)) jr]
  by_cases ex : j=16
  · subst j
    apply sixteen high (by omega) jr
    linarith only [er,congrArg (fun z : ℤ => z*(16*r^2-256)) sum]
  have bound : 2*b*(j*k-16*A^2)+4*(A-4)*j^2+128*A*j=256*A^2 := by
    linarith only [er,congrArg (fun z : ℤ => z*(j*k-16*A^2)) rb,
      congrArg (fun z : ℤ => z*16*j) sum]
  have cost : 2*b*(j*k-16*A^2)+128*A*j ≤ 256*A^2 := by
    linarith only [bound,mul_nonneg (show 0≤A-4 by omega) (sq_nonneg j)]
  have pos := mul_pos (show 0<2*b by omega) d
  have near : j<2*A := by
    apply lt_of_mul_lt_mul_left _ (show 0≤A by omega)
    linarith only [pos,cost]
  have step : (j-16)*A^2 ≤ j*k-16*A^2 := by
    have low : A^2≤k := by linarith only [sum,near,ap]
    linarith only [mul_le_mul_of_nonneg_left low jp.le]
  have lim : b*(j-16)<128 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg A)
    linarith only [cost,mul_le_mul_of_nonneg_left step bp.le,mul_pos ap jp]
  have hb : b≤127 := by nlinarith only [lim,show 17≤j by omega,bp]
  have sm : r≤j := by
    by_contra! bad
    nlinarith only [rb,hb,show 17≤j by omega,show j+1≤r by omega]
  have up : 1000≤A := by
    apply le_of_mul_le_mul_left _ jp
    linarith only [jr,mul_le_mul_of_nonneg_left sm ap.le,mul_le_mul_of_nonneg_left high jp.le]
  apply large_bound up (by omega) bp lim
  linarith only [bound,congrArg (fun z : ℤ => z*(2*b*j)) sum]

#print axioms descent
end ErdosWoods.Three.Benelux.Dividing.Eight
