import Three.BeneluxFourthDivisor

/-! # The incompatible size estimates in the odd case -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem incompatible {X V A : ℤ} (high : 1000≤X) (vp : 0<V)
    (ap : 0≤A) (upper : V≤(2*(A-25))^4)
    (low : 4*X^4≤(A+8)*V) (sep : 200≤A → A^7<16384*X^4) : False := by
  have big : 200≤A := by
    by_contra! small
    have b := pow_le_pow_left₀ (abs_nonneg (2*(A-25)))
      (show |2*(A-25)|≤350 by rw [abs_le];omega) 4
    rw [Even.pow_abs (show Even 4 from ⟨2,rfl⟩)] at b
    linarith only [upper,b,low,
      mul_le_mul_of_nonneg_right (show A+8≤208 by omega) vp.le,
      pow_le_pow_left₀ (by decide : (0:ℤ)≤1000) high 4]
  have strict : 0<A^7-65536*(A+8)*(A-25)^4 := by
    let q := A-200
    have qp : 0≤q := by unfold q;omega
    rw [show A=q+200 by unfold q;ring]
    ring_nf
    positivity
  linarith only [low,sep big,strict,mul_le_mul_of_nonneg_left upper (show 0≤A+8 by omega)]

theorem odd_impossible {X V W M s t : ℕ} (high : 1000≤X)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*W=X^8)
    (v : 2*V=2+s*(X^2-1)) (w : 2*W=2+t*(X^2-1))
    (me : M*(X^2-1)+1=V^2*((X^2-1)+1)) (dvd : M∣(X^2-1)^8)
    (ex : (2*(X:ℤ)^2+2-s)^2≠25*(V:ℤ)) : False := by
  have xp : 1<X^2 := by nlinarith only [high]
  have pv : 0<V := by omega
  have pw : 0<W := by omega
  have pr : (V:ℤ)*W=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,ap,k⟩ := first (by omega) v pr
  have e : (2*(X:ℤ)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have nz : A≠25 := by rintro rfl;exact ex e
  have a := odd_estimates (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) pr v w ap e
  apply incompatible (show 1000≤(X:ℤ) by omega) (by omega) ap _ a.1 a.2
  apply endpoint_cap (s:=(s:ℤ)) (by omega) (by omega) me _ _ nz dvd
  · push_cast [Nat.cast_sub xp.le]
    exact v
  push_cast [Nat.cast_sub xp.le]
  rw [sub_add_cancel]
  exact e

#print axioms odd_impossible
end ErdosWoods.Three.Benelux.Dividing.Nine
