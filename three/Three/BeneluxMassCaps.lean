import Three.BeneluxMassMeasure

/-! # Direct bounds on the center under the next two power caps -/

set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared

private theorem tiny {X A V : ℤ} {d k n : ℕ} (_xp : 0<X) (vp : 0<V) (ap : 129≤A)
    (low : 4*X^4 ≤ (A+8)*V) (dvd : V∣A^d) (h : A<2^k) (cmp : k*(d+1)≤n*4) :
    X<2^n := by
  have pa : 0<A := by omega
  have lim := Int.le_of_dvd (pow_pos pa d) dvd
  have a : X^4<A^(d+1) := by
    rw [pow_succ A d]
    linarith only [low,mul_lt_mul_of_pos_right (show A+8<4*A by omega) vp,
      mul_le_mul_of_nonneg_left lim pa.le]
  have r := a.trans (pow_lt_pow_left₀ h pa.le (Nat.succ_ne_zero d))
  rw [←pow_mul] at r
  by_contra! bad
  have e := pow_le_pow_left₀ (show 0≤(2:ℤ)^n by positivity) bad 4
  rw [←pow_mul] at e
  exact r.not_ge ((pow_le_pow_right₀ (by decide : (1:ℤ)≤2) cmp).trans e)

private theorem bound31 {X A V : ℤ} (vp : 0<V) (ap : 129≤A)
    (low : 4*X^4 ≤ (A+8)*V) (limit : A^31<2^(34*31)*V)
    (b : V<256*A^15) : X<2^268 := by
  have pa : 0<A := by omega
  rw [show 34*31=1054 by decide] at limit
  have a : A^16<2^1062 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤A^15 by positivity)
    linarith only [limit,b]
  have h : X^4<2^7*A^16 := by
    linarith only [low,mul_lt_mul_of_pos_right (show A+8<2*A by omega) vp,
      mul_lt_mul_of_pos_left b pa]
  by_contra! bad
  linarith only [h,a,pow_le_pow_left₀ (by positivity : 0≤(2:ℤ)^268) bad 4]

private theorem bound35 {X A V : ℤ} (vp : 0<V) (ap : 129≤A)
    (low : 4*X^4 ≤ (A+8)*V) (limit : A^35<2^(34*35)*V^2)
    (b : V<256*A^17) : X<2^5429 := by
  have pa : 0<A := by omega
  rw [show 34*35=1190 by decide] at limit
  have a : A<2^1206 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤A^34 by positivity)
    linarith only [limit,pow_lt_pow_left₀ b vp.le (by decide : 2≠0)]
  have h : X^4<2^7*A^18 := by
    linarith only [low,mul_lt_mul_of_pos_right (show A+8<2*A by omega) vp,
      mul_lt_mul_of_pos_left b pa]
  by_contra! bad
  have q := pow_le_pow_left₀ (by positivity : 0≤(2:ℤ)^5429) bad 4
  have w := h.trans (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ a pa.le (by decide : 18≠0))
    (by positivity : 0<(2:ℤ)^7))
  rw [←pow_mul,←pow_add] at w
  rw [←pow_mul] at q
  exact w.not_ge ((pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by decide)).trans q)

theorem bounds {X V B : ℕ} {A s : ℤ} (high : 1000≤X) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (height : (A+8)^8 < 2^31*(X:ℤ)^2)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) (xo : ¬2∣X) :
    (V∣B^31 → X<2^268) ∧ (V∣B^35 → X<2^5429) := by
  obtain ⟨low,e,l₁,l₂⟩ := linear high prod v ap res height sum xo
  have xp : 0<(X:ℤ) := by omega
  have vp : 0<(V:ℤ) := by
    have : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (show 0<X^8 from Nat.pow_pos (by omega)))
    omega
  have d (n : ℕ) (np : 0<n) (dv : V∣B^n) : (V:ℤ)∣A^n :=
    dvd_trans (by exact_mod_cast gcd_power np dv : (V:ℤ) ∣ (↑(V.gcd B):ℤ)^n)
      (pow_dvd_pow_of_dvd (common_parameter prod sum) _)
  constructor
  · intro dv
    have dvd := d 31 (by decide) dv
    rcases clear8 ap (by omega) vp v e dvd with a|b
    · exact_mod_cast tiny (n:=268) xp vp ap low dvd a (by decide)
    exact_mod_cast bound31 vp ap low (l₁ dv) b
  intro dv
  have dvd := d 35 (by decide) dv
  rcases clear9 ap (by omega) vp v e dvd with a|b
  · exact_mod_cast tiny (n:=5429) xp vp ap low dvd a (by decide)
  exact_mod_cast bound35 vp ap low (l₂ dv) b

#print axioms bounds
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
