import Three.BeneluxQuotCore
import Three.BeneluxScoreGap

/-!
# Independence of the three quotients from the endpoint multiplier

Suppose a positive power of s+1 is a product of powers of U, V, W.
Each endpoint must actually occur, by support. If V occurs too, it
is a power of 3. The split factors at U and W give a quadratic upper
bound on s, and all three orders are incompatible.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace ErdosWoods.Three.Benelux.Shared

theorem quotient_coprime {x y U V W : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (m : y+1=(x+1)*V) (r : y+2 = (x+2)*W)
    {s : ℕ} (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    U.Coprime W ∧ U.Coprime V ∧ W.Coprime V := by
  have d : U ∣ y := by rw [l];exact dvd_mul_left _ _
  have e : V ∣ y+1 := by rw [m];exact dvd_mul_left _ _
  have f : W ∣ y+2 := by rw [r];exact dvd_mul_left _ _
  obtain ⟨_,_,cp,_⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  exact ⟨cp,Nat.Coprime.of_dvd d e (by simp),Nat.Coprime.of_dvd f e (by change (y+1+1).Coprime (y+1);simp)⟩

private theorem pure_component {A U s h n : ℕ} (up : 1 < U) (hp : 0 < h)
    (pa : U^h = A^n) (low : s+1 ≤ U) (ds : A ∣ s+1) :
    1 < A ∧ A ∣ U := by
  have big : 1 < A^n := pa ▸ one_lt_pow₀ up hp.ne'
  have ap : 1 < A := by
    by_contra! small
    have t := Nat.pow_le_pow_left small n
    rw [one_pow] at t
    omega
  have le : A ≤ U := (Nat.le_of_dvd (by omega) ds).trans low
  have bn : h ≤ n := by
    by_contra! gt
    have t := (Nat.pow_le_pow_left le h).trans_eq pa
    exact (Nat.pow_lt_pow_right ap gt).not_ge t
  exact ⟨ap,(Nat.pow_dvd_pow_iff hp.ne').mp ((Nat.pow_dvd_pow A bn).trans pa.symm.dvd)⟩

private theorem present {U s n b T : ℕ} (up : 1 < U) (np : 0<n)
    (cop : U.Coprime T) (h : U^b*T=(s+1)^n)
    (sub : ∀ p : ℕ, p.Prime → p ∣ U → p ∣ s+1) : 0 < b := by
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show U≠1 by omega)
  have f := (sub p hp dv).trans (dvd_pow_self (s+1) np.ne')
  by_contra! low
  rw [←h,Nat.eq_zero_of_le_zero low,pow_zero,one_mul] at f
  have d := Nat.dvd_gcd dv f
  rw [cop.gcd_eq_one] at d
  exact hp.not_dvd_one d

theorem quotient_three_no_product {x y s U V W : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : y = x*U) (m : y+1=(x+1)*V) (r : y+2 = (x+2)*W)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    {n a b c : ℕ} (np : 0 < n) : U^a*V^b*W^c ≠ (s+1)^n := by
  intro h
  have bp : 0<b := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero,mul_one] at h
    exact quotient_no_product hx lt same l r eq np h
  obtain ⟨up,wp,uw,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  obtain ⟨_,uv,wv⟩ := quotient_coprime hx lt same l m r eq
  have h1 : U^a*(V^b*W^c) = (s+1)^n := by rwa [←mul_assoc]
  have h2 : V^b*(U^a*W^c) = (s+1)^n := by rwa [←mul_assoc,mul_comm (V^b)]
  have h3 : W^c*(U^a*V^b) = (s+1)^n := by rwa [mul_comm (W^c)]
  have o1 := (uv.pow_right b).mul_right (uw.pow_right c)
  have o2 := (uv.symm.pow_right a).mul_right (wv.symm.pow_right c)
  have o3 := (uw.symm.pow_right a).mul_right (wv.pow_right b)
  have ap := present up np o1 h1 (fun p hp d => (support p hp (dvd_mul_of_dvd_left d _)).1)
  have cp := present wp np o3 h3 (fun p hp d => (support p hp (dvd_mul_of_dvd_right d _)).1)
  obtain ⟨A,pa⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (o1.pow_left a).gcd_eq_one) h1
  obtain ⟨B,pb⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (o2.pow_left b).gcd_eq_one) h2
  obtain ⟨C,pc⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (o3.pow_left c).gcd_eq_one) h3
  have split : s+1=B*(A*C) := (Nat.pow_left_inj np.ne').mp
    (by rw [mul_pow,mul_pow,←pa,←pb,←pc,h2])
  have as : A ∣ s+1 := by rw [split];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have bs : B ∣ s+1 := by rw [split];exact dvd_mul_right _ _
  have cs : C ∣ s+1 := by rw [split];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have e : 2*y = 2*x+x*(x+1)*(x+2)*s := by omega
  have u : 2*U=2+(x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have v : 2*V=2+x*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [e,m]
  have w : 2*W=2+x*(x+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have lo : s+1 ≤ W := by
    have z := Nat.mul_le_mul_right s (by nlinarith : 2 ≤ x*(x+1))
    omega
  have hi : s+1 ≤ U := by
    have z := Nat.mul_le_mul_right s (by nlinarith : 2 ≤ (x+1)*(x+2))
    omega
  have med : s+1 ≤ V := by
    have z := Nat.mul_le_mul_right s (by nlinarith : 2 ≤ x*(x+2))
    omega
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←m];omega)
  obtain ⟨bt,bv⟩ := pure_component vp bp pb med bs
  obtain ⟨three,dx⟩ := centre_common (same 1 (by decide)) m (by linarith only [v]) bt bs bv
  rw [three] at pb split
  obtain ⟨t,_,pv⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((dvd_pow_self V bp.ne').trans pb.dvd)
  have tp : 0<t := by by_contra! no;rw [Nat.eq_zero_of_le_zero no,pow_zero] at pv;omega
  obtain ⟨_,ua,p,k,kp,pu,pk⟩ := powered_factor up ap pa
    ((Nat.le_of_dvd (by omega) as).trans hi) (period_even (m:=x+1) u)
  obtain ⟨_,wc,q,j,jp,qw,qj⟩ := powered_factor wp cp pc
    ((Nat.le_of_dvd (by omega) cs).trans lo) (period_even w)
  have size := three_split_size hx lt same l r eq split ua wc dx
  obtain ⟨dk,dj⟩ := adjacent_gcd hx lt same l m r eq size pu pv qw kp tp jp
  have res : s ∣ 2*(3^t-1) := by
    refine ⟨x*(x+2),?_⟩
    rw [←pv]
    have f := Nat.sub_add_cancel (show 1≤V by omega)
    linarith only [f,v]
  have small := centre_period kp jp tp dk dj split pk qj res
  obtain ⟨z,low,hz⟩ := dividing_gap hx lt same ⟨_,l⟩ ⟨_,m⟩ ⟨_,r⟩
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+1)*(x+2)) (eq.symm.trans hz)
  omega

#print axioms quotient_three_no_product

end ErdosWoods.Three.Benelux.Shared
