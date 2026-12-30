import Three.BeneluxTurnHeight
import Three.BeneluxTurnPolynomial
import Three.BeneluxLastEndpoints
import Three.BeneluxScorePrimes

/-!
# The endpoint quotients after seven steps of descent

The two endpoint gcds are coprime and greater than one. Thus their
product is at least j(j+1), where j is the smaller one. The separate
divisor of A-25 lets us use this strict separation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn
open Shared

private theorem one_size {A X V f k : ℤ} (ap : 129≤A) (kp : 0≤k) (small : 4*k≤A)
    (fp : 7500<f) (ht : A^6*(f-8)<8388608*X^2) (low : 4*X^4≤(A+8)*V) (vp : 0<V) :
    2*k^11<V := by
  have pa : 0<A := by omega
  have height : A^6<1120*X^2 := by
    linarith only [ht,mul_lt_mul_of_pos_left (show 7492<f-8 by omega)
      (show 0<A^6 by positivity),sq_nonneg X]
  apply lt_of_mul_lt_mul_left _ pa.le
  have k0 := pow_le_pow_left₀ (by positivity) small 11
  have h := pow_lt_pow_left₀ height (by positivity) (by decide : 2≠0)
  linarith only [h,low,mul_le_mul_of_nonneg_left k0 pa.le,
    mul_le_mul_of_nonneg_right (show A+8≤2*A by omega) vp.le,mul_pos pa vp]

private theorem gcd_lower {x y U : ℕ} (hx : 0<x) (hu : 1<U)
    (same : y.primeFactors ⊆ x.primeFactors) (h : y=x*U) : 2≤U.gcd x := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show U≠1 by omega)
  have dy : p∣y := by rw [h];exact dvd_mul_of_dvd_right d _
  have : 0<U := by omega
  have dx := Nat.dvd_of_mem_primeFactors (same (hp.mem_primeFactors dy
    (show y≠0 by rw [h];positivity)))
  exact hp.two_le.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hx) (Nat.dvd_gcd d dx))

private theorem compare {A X V z : ℤ} {g h : ℕ}
    (ap : 129≤A) (gp : 2≤g) (hp : 2≤h) (cop : g.Coprime h)
    (f : 2*(↑(g*h):ℤ)∣A-25) (zp : 7500<z) (sq : 1024^2*A<(z+4096)^2)
    (ht : A^6*(z-8)<8388608*X^2) (low : 4*X^4≤(A+8)*V) (vp : 0<V) :
    2*(g:ℤ)^11<V ∧ 2*(h:ℤ)^11<V ∧ 5*(↑(min g h):ℤ)^21<4*V := by
  have ne : g≠h := by
    intro eg
    rw [eg] at cop
    have k := cop.gcd_eq_one
    rw [Nat.gcd_self] at k
    omega
  have sep : 2*(g:ℤ)*h+25≤A := by
    have r : (↑(2*(g*h):ℕ):ℤ)∣A-25 := by push_cast;rw [←Nat.cast_mul];exact f
    have a := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp r)
    have b : 2*(↑(g*h):ℤ)≤A-25 := by omega
    rw [Nat.cast_mul] at b
    linarith
  have hg : 2≤(g:ℤ) := by omega
  have hh : 2≤(h:ℤ) := by omega
  refine ⟨one_size ap (by omega) (by nlinarith only [sep,hg,hh]) zp ht low vp,
    one_size ap (by omega) (by nlinarith only [sep,hg,hh]) zp ht low vp,?_⟩
  let j : ℤ := ↑(min g h)
  have sm : 2*j*(j+1)+25≤A := by
    dsimp [j]
    rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le]
      nlinarith only [sep,hg,show (g:ℤ)+1≤h by omega]
    rw [min_eq_right l.le]
    nlinarith only [sep,hh,show (h:ℤ)+1≤g by omega]
  have b : 2*max 6 j*(max 6 j+1)+25≤A := by
    rcases le_total 6 j with l|l
    · rw [max_eq_right l];exact sm
    rw [max_eq_left l];omega
  have q := endpoint_size ap (le_max_left ..) b zp sq ht low vp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0≤(↑(min g h):ℤ)) (le_max_right (6:ℤ) j) 21)
    (by decide)) q

private theorem endpoint_power_bound {a b u k : ℕ} (ha : 0<a) (hk : 0<k)
    (h : b=a*u) (d : b∣a^(k+1)) : u ≤ (u.gcd a)^k := by
  rw [h,pow_succ' a k] at d
  have g := gcd_power hk (Nat.dvd_of_mul_dvd_mul_left ha d)
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ ha)) g

theorem odd_twenty_two {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    (¬ y∣x^12) ∧ (¬ y+2∣(x+2)^12) ∧ ¬(y∣x^22 ∧ y+2∣(x+2)^22) := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ :=
    center_factors hx lt same ⟨U,l⟩ m ⟨W,r⟩ gap cap
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,ap,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same ⟨U,l⟩ mid ⟨W,r⟩ gap par e
  obtain ⟨res,d,_⟩ := divisor_data hx lt same l mid r gap par e
  have f := separate_divisor hx lt same l mid r gap par e
  rw [mul_assoc,←Nat.cast_mul] at f
  obtain ⟨low,_,u,ul,parity,sm,law⟩ :=
    odd_orientation (by omega : (1000:ℤ)≤x+1) (by omega : 0<(V:ℤ)) (by omega : 0<(B:ℤ))
      (by omega : 74≤(s:ℤ)) (by omega : 74≤(t:ℤ)) (by omega) pr v w (by omega : 0≤A) e
  obtain ⟨z,zp,sq,ht⟩ := deep_height (by omega) ul a res parity sm law
  have left : y.primeFactors⊆x.primeFactors := (same 0 (by decide)).symm.subset
  have right := (same 2 (by decide)).symm.subset
  obtain ⟨up,wp,cop,_⟩ := endpoint_support hx lt left right l r gap
  have co := Nat.Coprime.of_dvd (Nat.gcd_dvd_left U x) (Nat.gcd_dvd_left W (x+2)) cop
  have rp : 0<x+2 := by omega
  obtain ⟨i,j,k⟩ := compare a (gcd_lower hx up left l) (gcd_lower rp wp right r)
    co f zp sq ht low (by omega)
  have ii : 2*(U.gcd x)^11<V := by exact_mod_cast i
  have jj : 2*(W.gcd (x+2))^11<V := by exact_mod_cast j
  have kk : 5*(min (U.gcd x) (W.gcd (x+2)))^21<4*V := by exact_mod_cast k
  have vl : V≤U := by
    apply Nat.le_of_mul_le_mul_left _ hx
    linarith only [l,mid,vp]
  have vr : 4*V≤5*W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x+1 by omega)
    linarith only [mid,r,mul_le_mul_of_nonneg_right (show 3≤x by omega) (Nat.zero_le W)]
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have := endpoint_power_bound hx (by decide : 0<11) l h
    omega
  · have := endpoint_power_bound rp (by decide : 0<11) r h
    omega
  rintro ⟨a,b⟩
  have bound := endpoint_power_bound hx (by decide : 0<21) l a
  have other := endpoint_power_bound rp (by decide : 0<21) r b
  rcases le_total (U.gcd x) (W.gcd (x+2)) with h|h
  · rw [min_eq_left h] at kk
    omega
  rw [min_eq_right h] at kk
  omega

#print axioms odd_twenty_two
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
