import Three.BeneluxQuotOrder

/-!
# Common exponents of nearby quotients

When the multiplier is at most cubic, each pair of quotient powers
has common exponent dividing three. We use the nonsquare obstruction
at the two original positions and the spacing of fifth powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ErdosWoods.Three.Benelux.Shared

private theorem near_gcd {a b i j X s : ℕ} (xp : 0 < X) (sp : 0 < s)
    (ip : 0 < i) (_jp : 0 < j) (big : b^j < a^i) (low : X^2*s ≤ 4*b^j)
    (high : a^i ≤ b^j + X*s) (ss : s < 8*X^3)
    (ns : ¬∃ u v : ℕ, a^i=u^2 ∧ b^j=v^2) : i.gcd j ∣ 3 := by
  let d := i.gcd j
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ ip
  obtain ⟨r,rh⟩ := Nat.gcd_dvd_left i j
  obtain ⟨t,th⟩ := Nat.gcd_dvd_right i j
  have f : a^i=(a^r)^d := by rw [←pow_mul,mul_comm r];exact congrArg (a^·) rh
  have g : b^j=(b^t)^d := by rw [←pow_mul,mul_comm t];exact congrArg (b^·) th
  have odd : ¬ 2 ∣ d := by
    rintro ⟨z,hz⟩
    exact ns ⟨(a^r)^z,(b^t)^z,by rw [f,hz,mul_comm 2,pow_mul],by rw [g,hz,mul_comm 2,pow_mul]⟩
  by_cases five : 5 ≤ d
  · rw [f,g] at big high
    rw [g] at low
    have bp : 0 < b^t := by
      by_contra! no
      rw [Nat.eq_zero_of_le_zero no,zero_pow dp.ne',mul_zero] at low
      exact (Nat.mul_pos (Nat.pow_pos xp) sp).not_ge low
    have clash := power_spacing_le five xp sp bp big high low
    omega
  change d ∣ 3
  rcases (show d=1 ∨ d=3 by omega) with H|H
  · rw [H]; decide
  exact H.dvd

theorem adjacent_gcd {x y s U V W p q a k n l : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (left : y=x*U) (mid : y+1=(x+1)*V) (right : y+2=(x+2)*W)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s) (ss : s < 8*(x+1)^3)
    (pu : U=p^k) (pv : V=a^n) (pw : W=q^l) (kp : 0<k) (np : 0<n) (lp : 0<l) :
    k.gcd n ∣ 3 ∧ l.gcd n ∣ 3 := by
  have sp : 0 < s := by
    by_contra! f
    rw [show s=0 by omega,mul_zero] at eq
    omega
  have e : 2*y = 2*x+x*(x+1)*(x+2)*s := by omega
  have u : 2*U=2+(x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,left]
  have v : 2*V=2+x*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [e,mid]
  have w : 2*W=2+x*(x+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,right]
  have wlo : (x+1)^2*s ≤ 4*W := by
    linarith only [w,Nat.mul_le_mul_right ((x+1)*s) (by omega : x+1 ≤ 2*x)]
  have vu : V < U := by linarith only [u,v,Nat.mul_pos (by omega : 0 < x+2) sp]
  have wv : W < V := by linarith only [v,w,Nat.mul_pos (by omega : 0 < x) sp]
  have diff : U = W+(x+1)*s := by linarith only [u,w]
  constructor
  · apply near_gcd (a:=p) (b:=a) (by omega : 0 < x+1) sp kp np
      (by rw [←pu,←pv];omega) (by rw [←pv];omega) (by rw [←pu,←pv];omega) ss
    rintro ⟨m,t,hm,ht⟩
    have ns := Overlap.positions (by omega) lt same (i:=0) (j:=1) (by decide) (by decide)
    change ¬ IsSquare (x*y*((x+1)*(y+1))) at ns
    exact ns ⟨x*m*((x+1)*t),by rw [mid,left,pv,pu,hm,ht];ring⟩
  · rw [Nat.gcd_comm]
    apply near_gcd (a:=a) (b:=q) (by omega : 0 < x+1) sp np lp
      (by rw [←pv,←pw];omega) (by rw [←pw];omega) (by rw [←pv,←pw];omega) ss
    rintro ⟨m,t,hm,ht⟩
    have ns := Overlap.positions (by omega) lt same (i:=1) (j:=2) (by decide) (by decide)
    exact ns ⟨(x+1)*m*((x+2)*t),by rw [mid,right,pv,pw,hm,ht];ring⟩

end ErdosWoods.Three.Benelux.Shared
