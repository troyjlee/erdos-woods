import Three.BeneluxQuotPeriod

/-!
# Size of the endpoint multiplier when its support splits in two

A prime-power factor of s+1 supported on one endpoint quotient divides
that quotient itself, because each quotient is larger than s+1.
It must then divide a product of two factors differing by three.
At least one of the two bases is different from three.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ErdosWoods.Three.Benelux.Shared

private theorem component {p a k s z t : ℕ} (hp : p.Prime) (split : p^a ∣ s+1)
    (eq : 2*p^k = 2*(s+1)+z*t*s) : p^a ∣ z*t := by
  have big : p^a ≤ p^k := (Nat.le_of_dvd (by omega) split).trans (by omega)
  have h : a ≤ k := by
    by_contra! lt
    exact (Nat.pow_lt_pow_right hp.one_lt lt).not_ge big
  have cp : Nat.Coprime (p^a) s := Nat.Coprime.coprime_dvd_left split
    (by simp)
  have d := dvd_mul_of_dvd_right (Nat.pow_dvd_pow p h) 2
  rw [eq,←Nat.dvd_add_iff_right (dvd_mul_of_dvd_right split 2)] at d
  exact cp.dvd_of_dvd_mul_right d

theorem split_size {x p q a b k l s : ℕ} (hx : 1 < x)
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (px : p ∣ x) (qx : q ∣ x+2)
    (eq : s+1 = p^a*q^b)
    (u : 2*p^k = 2*(s+1)+x*(x+3)*s)
    (w : 2*q^l = 2*(s+1)+(x+2)*(x-1)*s) : s < 8*(x+1)^3 := by
  have da : p^a ∣ s+1 := by rw [eq]; exact dvd_mul_right _ _
  have db : q^b ∣ s+1 := by rw [eq]; exact dvd_mul_left _ _
  have dp := component hp da u
  have dq := component hq db w
  have u1 : p^a ≤ x*(x+3) := Nat.le_of_dvd (by positivity) dp
  have u2 : q^b ≤ (x+2)*(x-1) := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) dq
  suffices p^a*q^b ≤ (2*(x+1))^3 by rw [mul_pow] at this; omega
  by_cases three : p = 3
  · have cp : q.Coprime (x-1) := by
      apply hq.coprime_iff_not_dvd.mpr
      intro h
      have dv : q ∣ 3 := (Nat.dvd_add_iff_right h).mpr (by rwa [show x-1+3=x+2 by omega])
      exact ne (three.trans (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv).resolve_left hq.ne_one).symm)
    have small : q^b ≤ x+2 := Nat.le_of_dvd (by omega) ((cp.pow_left b).dvd_of_dvd_mul_right dq)
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (u1.trans (Nat.mul_le_mul (by omega) (by omega))) (small.trans (by omega))
  · have cp : p.Coprime (x+3) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have dv : p ∣ 3 := (Nat.dvd_add_iff_right px).mpr h
      exact three (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv).resolve_left hp.ne_one)
    have small : p^a ≤ x := Nat.le_of_dvd (by omega) ((cp.pow_left a).dvd_of_dvd_mul_right dp)
    rw [pow_succ',pow_two]
    exact Nat.mul_le_mul (small.trans (by omega)) (u2.trans (Nat.mul_le_mul (by omega) (by omega)))

/-- Under the cubic size bound on the multiplier, the exponents of the
two endpoint quotient powers can have no common factor greater than three. -/
theorem common_power_small {x y s p q k l : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ll : y = x*p^k) (rr : y+2 = (x+2)*q^l)
    (gap : 2*(y-x) = x*(x+1)*(x+2)*s) (small : s < 8*(x+1)^3) : k.gcd l ≤ 3 := by
  have hs : 0 < s := by
    by_contra! f
    rw [show s=0 by omega,mul_zero] at gap
    omega
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left k l
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right k l
  have u : y = x*(p^i)^(k.gcd l) := by rw [←pow_mul,mul_comm i,←hi,ll]
  have w : y+2 = (x+2)*(q^j)^(k.gcd l) := by rw [←pow_mul,mul_comm j,←hj,rr]
  by_contra! large
  have hd : 5 ≤ k.gcd l := by
    by_contra! sm
    rw [show k.gcd l = 4 by omega] at u w
    exact endpoint_no_squares hx lt same ⟨(p^i)^2,(q^j)^2,by rw [u,←pow_mul (p^i) 2 2],by rw [w,←pow_mul (q^j) 2 2]⟩
  have eq : 2*y = 2*x+x*(x+1)*(x+2)*s := by omega
  have a : 2*(p^i)^(k.gcd l) = 2+(x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [eq,u]
  have b : 2*(q^j)^(k.gcd l) = 2+x*(x+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [eq,w]
  have pos : 0 < q^j := by
    by_contra! le
    rw [show q^j=0 by omega,zero_pow (by omega : k.gcd l ≠ 0)] at b
    omega
  have e : (p^i)^(k.gcd l) = (q^j)^(k.gcd l)+(x+1)*s := by linarith only [a,b]
  have lo : (x+1)^2*s ≤ 4*(q^j)^(k.gcd l) := by
    linarith only [b,Nat.mul_le_mul_right ((x+1)*s) (by omega : x+1 ≤ 2*x)]
  have bound := power_spacing hd (by omega : 0 < x+1) hs pos e lo
  omega

end ErdosWoods.Three.Benelux.Shared
