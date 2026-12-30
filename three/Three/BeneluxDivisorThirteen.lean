import Three.BeneluxDivisorEleven

/-! # A further gain for multipliers congruent to one modulo four -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem incompatible_thirteen {X V A : ℤ} (high : 1000≤X)
    (ap : 129≤A) (upper : 4096*V≤(A-25)^6)
    (low : 4*X^4≤(A+8)*V) (sep : 200≤A → A^7<16384*X^4) : False := by
  have f : 16384*X^4 ≤ (A+8)*(A-25)^6 := by
    linarith only [low,mul_le_mul_of_nonneg_left upper (show 0≤A+8 by omega)]
  have big : 200≤A := by
    by_contra! h
    have b := pow_le_pow_left₀ (by omega : 0≤A-25) (by omega : A-25≤175) 6
    have u := mul_le_mul (show A+8≤208 by omega) b (pow_nonneg (by omega) _) (by decide)
    linarith only [f,u,pow_le_pow_left₀ (by decide : (0:ℤ)≤1000) high 4]
  have k : (A+8)*(A-25) ≤ A^2 := by nlinarith only [big]
  have u := mul_le_mul k (pow_le_pow_left₀ (by omega : 0≤A-25) (by omega : A-25≤A) 5)
    (pow_nonneg (by omega) _) (sq_nonneg _)
  linarith only [u,f,sep big]

private theorem endpoint_power_13 {a b u : ℕ} (ha : 0<a) (h : b=a*u) (d : b∣a^13) :
    u ≤ (u.gcd a)^12 := by
  rw [h,pow_succ' a 12] at d
  have g := gcd_power (by decide : 0<12) (Nat.dvd_of_mul_dvd_mul_left ha d)
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ ha)) g

/-- If the two thirteenth powers both suffice, then the endpoint
divisor is forced to be exactly half the parameter difference. -/
theorem odd_thirteen_rigid {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9)
    (left : y∣x^13) (right : y+2∣(x+2)^13) :
    ∃ U W V : ℕ, ∃ A : ℤ, y=x*U ∧ y+2=(x+2)*W ∧ y+1=(x+1)*V ∧
      (2*((x:ℤ)+1)^2+2-s)^2=A*V ∧ 129≤A ∧
      A-25=2*(U.gcd x:ℤ)*(W.gcd (x+2):ℤ) ∧ s%4=3 ∧ ¬5∣U*W := by
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ :=
    center_factors hx lt same l m r gap cap
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,ap,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same l mid r gap par e
  have est := odd_estimates (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) pr v w ap e
  obtain ⟨U,hU⟩ := l
  obtain ⟨W,hW⟩ := r
  let G := U.gcd x * W.gcd (x+2)
  have d := separate_divisor hx lt same hU mid hW gap par e
  have gi : 2*(U.gcd x:ℤ)*(W.gcd (x+2):ℤ)=2*(G:ℤ) := by unfold G;push_cast;ring
  rw [gi] at d
  obtain ⟨_,_,j,_,k⟩ := divisor_data hx lt same hU mid hW gap par e
  by_cases q : (↑(4*G:ℕ):ℤ)≤A-25
  case neg =>
    push_cast at q
    obtain ⟨t,dt⟩ := d
    have u : t=1 := by nlinarith
    have dm : G∣U*W := Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have dy : G∣x*(x+2) := Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have bound := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (U*W) (by positivity))
      (Nat.dvd_gcd dm dy)
    refine ⟨U,W,V,A,hU,hW,mid,e,a,by rw [gi,dt,u,mul_one],?_,?_⟩
    · by_contra! bad
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp
        (show (↑(4*((U*W).gcd (x*(x+2))):ℕ):ℤ)∣A-25 by push_cast;exact j (by omega)))
      omega
    intro hit
    have mul : U*W ∣ y*(y+2) := by
      rw [hW,hU];exact Nat.mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)
    have dv : 5∣x*(x+2) := by
      rcases Nat.prime_five.dvd_mul.mp (hit.trans mul) with h|h
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
          (Nat.prime_five.mem_primeFactors h (by omega)))) _
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
        (Nat.prime_five.mem_primeFactors h (by omega)))) _
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp
      (show (↑(5*((U*W).gcd (x*(x+2))):ℕ):ℤ)∣A-25 by
        push_cast;exact k (by exact_mod_cast Nat.dvd_gcd hit dv)))
    omega
  exfalso
  have g : V^2 ≤ U*W := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<x*(x+2) by positivity)
    have p := congrArg₂ (fun a b : ℕ => a*b) hU hW
    have z : (y+1)^2=V^2*(x+1)^2 := by rw [mid];ring
    linarith only [p,z,Nat.pow_le_pow_left vp 2]
  have u : V≤G^6 := by
    have h : V^2 ≤ G^12 := by
      unfold G
      rw [mul_pow]
      exact g.trans (Nat.mul_le_mul (endpoint_power_13 hx hU left) (endpoint_power_13 (by omega) hW right))
    by_contra! bad
    have v1 := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    rw [←pow_mul,show 6*2=12 by decide] at v1
    omega
  apply incompatible_thirteen (by omega) a _ est.1 est.2
  have h := pow_le_pow_left₀ (by positivity) q 6
  push_cast at h
  linarith only [h,show (V:ℤ)≤(G:ℤ)^6 by exact_mod_cast u]

theorem odd_thirteen {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (res : s%4=1) (cap : y+1∣(x+1)^9) :
    ¬(y∣x^13 ∧ y+2∣(x+2)^13) := by
  rintro ⟨a,b⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k,_⟩ := odd_thirteen_rigid hx lt same l m r gap (by omega) cap a b
  omega

#print axioms odd_thirteen
end ErdosWoods.Three.Benelux.Dividing.Nine
