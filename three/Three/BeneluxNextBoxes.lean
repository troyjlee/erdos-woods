import Three.BeneluxNextFilter
import Three.BeneluxNextTrade
import Three.BeneluxNextHeight
import Three.BeneluxTightCross

/-!
# The two quotient lists at reverse exponent 42

The joint residual comparison gives an upper bound for each divisor.
The modulus in the last test is the known divisor of the smaller square entry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 3039875
namespace ErdosWoods.Three.Benelux.Next

private theorem residual {K R l h m p : ℕ}
    (large : 2^l ≤ K) (cap : K*R^m < 2^h) (limit : h ≤ l+p*m) :
    R < 2^p := by
  by_contra! ge
  apply cap.not_ge
  have w := Nat.mul_le_mul large (Nat.pow_le_pow_left ge m)
  rw [←pow_mul,←pow_add] at w
  exact (Nat.pow_le_pow_right (by decide) limit).trans w

private theorem cutoff {D E I J K L : ℕ} (hd : 0 < D) (he : 0 < E) (hj : 0 < J)
    (kl : 2^47 ≤ K) (ll : 2^114 ≤ L)
    (k : K*(D*I^41)^5 < 2^434 ∨ (K*(D*I^41)^10 < 2^886 ∧ K < 2^186))
    (l : L*(E^2*J^41)^8 < 2^1045 ∨ (L*(E^2*J^41)^16 < 2^2135 ∧ L < 2^404)) :
    I ≤ 4 ∧ J ≤ 8 ∧ D*I^41 < 2^84 ∧ E*J^20 < 2^64 := by
  have R : D*I^41 < 2^84 := by
    rcases k with k|⟨k,_⟩ <;> exact residual kl k (by decide)
  have S : E^2*J^41 < 2^128 := by
    rcases l with l|⟨l,_⟩ <;> exact residual ll l (by decide)
  refine ⟨?_,?_,R,?_⟩
  · by_contra! bad
    have a := (Nat.pow_le_pow_left (by omega : 5 ≤ I) 41).trans
      (Nat.le_mul_of_pos_left _ hd)
    omega
  · by_contra! bad
    have a := (Nat.pow_le_pow_left (by omega : 9 ≤ J) 41).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (n:=2) he))
    omega
  · apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul,←pow_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj (by decide : 20*2 ≤ 41))) S

theorem boxes {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) :
    ∃ A C D E I J d K L : ℕ,
      2 ≤ A ∧ A*I ≤ 34 ∧ 2 ≤ C ∧ C^2*J ≤ 211^2 ∧
      0 < I ∧ I ≤ 4 ∧ 0 < J ∧ J ≤ 8 ∧
      D ∣ A^40 ∧ E ∣ C^40 ∧ D*I^41 < 2^84 ∧ E*J^20 < 2^64 ∧
      K = A*(A^41/D)^2*I ∧ L = C^2*(C^41/E)^3*J ∧
      (x+i)^2 = (y+i)*K ∧ (x+j)^3 = (y+j)*L ∧
      2^47 ≤ K ∧ K < 2^414 ∧ 2^114 ≤ L ∧ L < 2^946 ∧
      (K*(D*I^41)^5 < 2^434 ∨ (K*(D*I^41)^10 < 2^886 ∧ K < 2^186)) ∧
      (L*(E^2*J^41)^8 < 2^1045 ∨ (L*(E^2*J^41)^16 < 2^2135 ∧ L < 2^404)) ∧
      (d=1 ∨ d=2) ∧ A.Coprime C ∧ d*L % A = d^3 % A ∧
      (d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0) ∧
      K^2 ≤ 4*L ∧ (L/K+7) % (A*(A^41/D)) ≤ 14 := by
  obtain ⟨high,_,miss,drop,_⟩ := Tight.height hx lt same hi hj hk ij jk ik sq cube seven
  have top := ceiling_42 hx lt hi hj hk ij jk ik sq cube seven back
  have split := Tight.uniform_height hx lt hi hj ij sq cube
  have low := Tight.square_cube_sharp hx lt high.le hi hj ij sq cube
  obtain ⟨A,r,D,I,u,hR⟩ := form_exact (by omega) (by omega) (by decide) sq back.1 miss
  obtain ⟨C,t,E,J,v,hS⟩ := form_exact (by omega) (by omega) (by decide) cube back.2.1 drop
  obtain ⟨a,b⟩ := trade hx lt hi hj hk ij jk ik sq cube seven back hR hS
  simp only [show 2-1=1 from rfl,pow_one] at a
  let K := A*r^2*I
  let L := C^2*t^3*J
  have sk : (x+i)^2=(y+i)*K := by
    simpa only [K,show 2-1=1 from rfl,pow_one] using u.quotient
  have cl : (x+j)^3=(y+j)*L := v.quotient
  have big : 2 ≤ x := by
    by_contra! little
    have p := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    have q := p.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 3) 2)
    omega
  have kk : y*K ≤ (2*x)^2 :=
    (Nat.mul_le_mul_right K (by omega : y ≤ y+i)).trans
      (sk.symm.trans_le (Nat.pow_le_pow_left (by omega) _))
  have ll : y*L ≤ (2*x)^3 :=
    (Nat.mul_le_mul_right L (by omega : y ≤ y+j)).trans
      (cl.symm.trans_le (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨ku,ks⟩ := filter_square hx (hx.trans lt) (Nat.mul_pos u.pd (Nat.pow_pos u.pi))
    a kk low split top
  obtain ⟨lu,ls⟩ := filter_cube hx (hx.trans lt) (Nat.mul_pos (Nat.pow_pos v.pd) (Nat.pow_pos v.pi))
    b ll low split top
  have kl := Tight.low_square hx high.le hi low sk
  have lb := Tight.low_cube hx high.le hj low cl
  obtain ⟨ip,jp,dp,ep⟩ := cutoff u.pd v.pd v.pi kl lb ks ls
  let d := (i-j)+(j-i)
  have gap : x+i+d=x+j ∧ y+i+d=y+j ∨ x+j+d=x+i ∧ y+j+d=y+i := by unfold d; omega
  have dd : d=1 ∨ d=2 := by unfold d;omega
  have cop := Tight.apart (by omega) u.ar v.ar u.hit v.hit (by omega : 0 < d) (by omega) (by omega)
  obtain ⟨moda,modc⟩ := Tight.cross ((dvd_mul_right _ _).trans u.hit) u.ay
    ((dvd_mul_right _ _).trans v.hit) v.ay sk cl gap
  obtain ⟨close,lower,upper,_⟩ := Tight.bounds (by omega) (by omega) kl sk cl (by omega : d ≤ 2) gap
  have dr : A^41/D = r := by rw [u.split,Nat.mul_div_cancel _ u.pd]
  have et : C^41/E = t := by rw [v.split,Nat.mul_div_cancel _ v.pd]
  refine ⟨A,C,D,E,I,J,d,K,L,u.wide,small_square u.split rfl ku ks,v.wide,small_cube v.split rfl lu ls,
    u.pi,ip,v.pi,jp,u.div,v.div,dp,ep,?_,?_,sk,cl,kl,ku,lb,lu,ks,ls,dd,cop,moda,modc,close,?_⟩
  · rw [dr]
  · rw [et]
  · have e := Nat.sub_add_cancel upper
    rw [dr,←e,Nat.add_mod,Nat.mod_eq_zero_of_dvd u.hit,Nat.add_zero,Nat.mod_mod]
    exact (Nat.mod_le _ _).trans (by omega)

#print axioms boxes
end ErdosWoods.Three.Benelux.Next
