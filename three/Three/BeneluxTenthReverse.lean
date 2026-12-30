import Three.BeneluxCenterSeven

/-!
# The complementary progression in the tenth-power case

If 2B = 2X + t(X²−1) and B divides X⁹, reducing the polynomial
(t⁴+12t²+16)X−4t³−8t modulo B gives an integral quotient H.
The next quotient K=2t³+24t−XH would vanish for X≥256t²,
forcing 5<H<6.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth

private theorem integral {X t B : ℤ} (e : 2*B=2*X+t*(X^2-1))
    (dvd : B ∣ X^9) :
    ∃ H : ℤ, H*B=X*(t^4+12*t^2+16)-4*t^3-8*t := by
  let T := 1-X^2
  let f := X*(t^4+12*t^2+16)-4*t^3-8*t
  have p : t*T ≡ 2*X [ZMOD B] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨2,by unfold T; linarith only [e]⟩
  have g : T^4*f ≡ 16*X^9 [ZMOD B] := by
    have id : T^4*f = X*((t*T)^4 + 12*(t*T)^2*T^2 + 16*T^4)
        -4*(t*T)^3*T-8*(t*T)*T^3 := by unfold f;ring
    rw [id]
    refine Int.ModEq.trans ((((p.pow 4).add (((p.pow 2).mul_left 12).mul_right (T^2))).add_right
      (16*T^4) |>.mul_left X).sub (((p.pow 3).mul_left 4).mul_right T) |>.sub
        ((p.mul_left 8).mul_right (T^3))) ?_
    unfold T
    change _ % B = _ % B
    apply congrArg (· % B)
    ring
  have rev : T*(1+X^2+X^4+X^6+X^8) ≡ 1 [ZMOD B] := by
    rw [Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_left dvd X using 1
    unfold T;ring
  have gf := (g.mul_left ((1+X^2+X^4+X^6+X^8)^4)).trans
    ((Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dvd 16)).mul_left _)
  rw [←mul_assoc,←mul_pow,mul_comm _ T,mul_zero] at gf
  have v := ((rev.pow 4).mul_right f).symm.trans gf
  rw [one_pow,one_mul,Int.modEq_zero_iff_dvd] at v
  obtain ⟨H,h⟩ := v
  exact ⟨H,(mul_comm _ _).trans h.symm⟩

private theorem zero {X t H : ℤ} (xp : 0<X) (tp : 40 ≤ t) (hh : 0<H) (lim : 32*H ≤ t)
    (p : X*H=2*t^3+24*t)
    (q : 32*X=12*t^3+64*t-t*H) : False := by
  have a : 200*t < t^3 := by
    linarith only [mul_lt_mul_of_pos_left
      (show 200<t^2 by nlinarith) (show 0<t by omega)]
  have b : t*H < t^3 := by
    rw [show t^3=t*t^2 by ring]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  rcases (show H≤5 ∨ 6≤H by omega) with low|high
  · linarith only [mul_le_mul_of_nonneg_left low
      xp.le,p,q,a,b,tp,
      mul_pos hh (show 0<t by omega)]
  linarith only [mul_le_mul_of_nonneg_left high
    xp.le,p,q,a,b,tp]


private theorem high_t {t H : ℤ} (tp : 0<t) (hh : 0<H)
    (cost : 256*t^3*H ≤ 2*(t^4+12*t^2+16)) : 40≤t ∧ 32*H≤t := by
  have m : 1 ≤ t^2 := by nlinarith
  have g := mul_le_mul_of_nonneg_left m (sq_nonneg t)
  have small : 4*H<t := by
    apply lt_of_mul_lt_mul_right _ (show 0≤t^3 by positivity)
    linarith only [m,g,cost]
  have m' : 25 ≤ t^2 := by nlinarith
  have g' := mul_le_mul_of_nonneg_right m' (sq_nonneg t)
  have high : 40*H<t := by
    apply lt_of_mul_lt_mul_right _ (show 0≤t^3 by positivity)
    linarith only [m',g',cost]
  omega

private theorem positive {X t B H : ℤ} (high : 256*t^2 ≤ X) (tp : 0<t) (bp : 0<B)
    (h : H*B=X*(t^4+12*t^2+16)-4*t^3-8*t) : 0<H := by
  apply pos_of_mul_pos_left _ bp.le
  rw [h]
  have a := mul_le_mul_of_nonneg_right high (show 0≤t^4+12*t^2+16 by positivity)
  have b : t^3≤t^4 := by exact pow_le_pow_right₀ (by omega) (by decide)
  have c : t≤t^2 := by nlinarith
  have d := mul_le_mul_of_nonneg_left (show 1≤t^2 by nlinarith)
    (show 0≤t^4+12*t^2+16 by positivity)
  linarith only [a,b,c,d,sq_nonneg t,sq_nonneg (t^2)]

private theorem bound {X t B : ℤ} (tp : 0<t) (bp : 0<B)
    (e : 2*B=2*X+t*(X^2-1)) (dvd : B ∣ X^9) : X < 256*t^2 := by
  by_contra! high
  have xp : 0<X := by nlinarith
  obtain ⟨H,h⟩ := integral e dvd
  have hh := positive high tp bp h
  have cost : 256*t^3*H ≤ 2*(t^4+12*t^2+16) := by
    apply le_of_mul_le_mul_right _ xp
    have a : 256*t^3*X≤2*B := by
      linarith only [e,mul_le_mul_of_nonneg_right high (show 0≤X*t by positivity),
        show t≤2*X by nlinarith]
    linarith only [mul_le_mul_of_nonneg_left a hh.le,h,pow_pos tp 3,tp]
  obtain ⟨step,lim⟩ := high_t tp hh cost
  let K := 2*t^3+24*t-X*H
  have k : K*(t*X+2)=12*t^3+64*t-t*H-32*X := by
    unfold K
    linear_combination -2*h+H*e
  have a : 200*t < t^3 := by
    linarith only [mul_lt_mul_of_pos_left
      (show 200<t^2 by nlinarith) tp]
  have b : t*H < t^3 := by
    rw [show t^3=t*t^2 by ring]
    exact mul_lt_mul_of_pos_left (by nlinarith) tp
  have kz : K=0 := by
    have d := mul_le_mul_of_nonneg_right high tp.le
    have f := mul_le_mul_of_nonneg_right step xp.le
    have p : 0<t*X+2 := by positivity
    rcases lt_trichotomy K 0 with neg|z|pos
    · linarith only [k,f,b,tp,a,xp,mul_le_mul_of_nonneg_right
        (show K ≤ -1 by omega) p.le]
    · exact z
    linarith only [k,d,xp,a,tp,mul_pos tp hh,
      mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) p.le]
  rw [kz] at k
  exact zero xp step hh lim (by unfold K at kz;linarith only [kz]) (by linarith only [k])

theorem reverse_height {X t B : ℕ} (high : 1000≤X) (tp : 0<t)
    (e : 2*B=2*X+t*(X^2-1)) (dvd : B ∣ X^9) : X < 256*t^2 := by
  have bp : 0<B := by omega
  zify [show 1≤X^2 by nlinarith] at e dvd ⊢
  exact bound (by omega) (by omega) e dvd

#print axioms reverse_height
end ErdosWoods.Three.Benelux.Dividing.Tenth
