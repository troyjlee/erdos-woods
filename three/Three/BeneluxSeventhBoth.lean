import Three.BeneluxSeventhBothBelow
import Three.BeneluxSeventhBothWide
import Three.BeneluxSeventhTight
import Three.BeneluxQuarticCenter

/-! # Neither complementary factor divides the twenty-seventh power of the other

The bound (A+8)¹⁵ < 2³⁰ X⁴ holds independently of the orientation.
Since 4 X⁴ ≤ (A+8) V, it gives (A+8)¹⁴ < 2²⁸ V, hence k² < 2²⁸ A¹³.
The offset sieve at the actual gcd h accounts for this larger error.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
open Shared

theorem excludes {A z k : ℤ} (ap : 129≤A) (res : A%8=1) (small : k^2<2^28*A^13)
    (dvd : k∣A^14) (eq : z^2=A^14+16*A^13-8*k) : False := by
  obtain ⟨u,l,r,sharp,eq,pos⟩ := offset ap res small eq
  obtain ⟨par,h,hp,odd,ha,hu,mod,cost⟩ := gcd_reduction ap res dvd eq
  by_cases sm : 8*h≤A
  · exact tiny ap res hp sm cost dvd par pos eq
  have large := lt_of_not_ge sm
  by_cases al : A<65537
  · exact below ap res al l r par ha mod large dvd eq
  obtain ⟨a,b⟩ := sharp (by omega)
  exact wide (by omega) res a b par odd large ha hu mod dvd eq

theorem no_parameter_power {A X V s : ℤ} (ap : 129≤A) (res : A%8=1)
    (high : A^14<2^28*V) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V) :
    ¬ V ∣ A^27 := by
  intro dvd
  have pos : 0<A := by omega
  have h : (2*X^2+2-s)^2∣(A^14)^2 := by
    rw [e,←pow_mul,show 14*2=27+1 by decide,pow_succ']
    exact mul_dvd_mul_left A dvd
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  have kv : k^2*V=A^27 := by
    have g := congrArg (fun u : ℤ => u^2) hk
    rw [mul_pow,e] at g
    apply mul_left_cancel₀ pos.ne'
    linarith only [g]
  have small : k^2 < 2^28*A^13 := by
    apply lt_of_mul_lt_mul_right _ vp.le
    linarith only [kv,mul_lt_mul_of_pos_right high (show 0<A^13 by positivity)]
  have id : (4*k*X^2-A^14)^2=A^14*(A^14+16*A^13-8*k) := by
    linarith only [congrArg (fun a : ℤ => 8*k^2*a) v,
      congrArg (fun a : ℤ => 8*k*(X^2-1)*a) hk,kv]
  have dv : (A^7)^2∣(4*k*X^2-A^14)^2 := by
    rw [id,←pow_mul]
    exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  apply excludes (z:=z) ap res small (by rw [hk];exact dvd_mul_left _ _)
  rw [hz,mul_pow,←pow_mul] at id
  exact mul_left_cancel₀ (by positivity : A^14≠0) id

private theorem separate (safe : Safe) {X V B : ℕ} {A s : ℤ} (high : 1000≤X)
    (prod : V*B=X^8) (vp : 0<V) (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (ht : ∃ f g : ℤ, 7500<f ∧ 0<g ∧ g%2=1 ∧ Crossing A f g ∧ g<8*f+32768 ∧
      A*(f*g+16777216)=(g-4*f-16384)^2 ∧ (A+7)^6*f<8388608*(X:ℤ)^2)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) :
    ¬ V∣B^27 := by
  have h : 1<(X:ℤ)^2 := by
    have x : 1000≤(X:ℤ) := by omega
    nlinarith only [x]
  have pr : (V:ℤ)*B=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  have e := (pair_criterion h (by omega) pr v (A:=A)).mpr (by rw [←pow_mul];exact sum)
  have pa : 0<A := by omega
  have px : 0<(X:ℤ) := by omega
  have vp' : 0<(V:ℤ) := by omega
  obtain ⟨f,g,fp,gp,og,cross,gu,law,cost⟩ := ht
  have power := tight_height safe ap res fp gp og cross gu law cost
  have upper : 4*(B:ℤ)≤(A+8)*(X:ℤ)^4 := by
    have u := pow_le_pow_left₀ (by omega : 0≤(X:ℤ)^2-1)
      (by omega : (X:ℤ)^2-1≤(X:ℤ)^2) 2
    linarith only [sum,vp',mul_le_mul_of_nonneg_left u pa.le]
  have low : 4*(X:ℤ)^4≤(A+8)*V := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(X:ℤ)^4)
    linarith only [pr,mul_le_mul_of_nonneg_left upper vp'.le]
  have h₁ : A^14<2^28*V := by
    apply lt_of_mul_lt_mul_right _ (show 0≤A+8 by omega)
    linarith only [power,low,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ pa.le (show A≤A+8 by omega) 14) (show 0≤A+8 by omega)]
  have d := common_parameter prod sum
  intro dv
  apply no_parameter_power ap res h₁ vp' v e
  exact dvd_trans (by exact_mod_cast gcd_power (by decide : 0<27) dv :
    (V:ℤ) ∣ (↑(V.gcd B):ℤ)^27) (pow_dvd_pow_of_dvd d 27)

theorem separated_twenty_seven (safe : Safe) {X V B : ℕ} {s t A : ℤ} (high : 1000≤X)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1)) (w : 2*(B:ℤ)=2+t*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*(X:ℤ)^2+2-s)^2=A*V) :
    ¬ V∣B^27 ∧ ¬ B∣V^27 := by
  have pos : 0<X := by omega
  have vp : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
  have bp : 0<B := Nat.pos_of_mul_pos_left (prod ▸ (by positivity : 0<X^8))
  have xp : 1<X^2 := by nlinarith
  have pr : (V:ℤ)*B=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  have h : 1<(X:ℤ)^2 := by exact_mod_cast xp
  have sum := (pair_criterion h (by omega) pr v).mp e
  rw [←pow_mul,show 2*2=4 by decide] at sum
  obtain ⟨_,_,u,ul,parity,sm,law⟩ :=
    odd_orientation (by omega) (by omega) (by omega) lo tl par pr v w (by omega : 0≤A) e
  have ht := tight_steps (by omega) ul ap res parity sm law
  exact ⟨separate safe high prod vp v ap res ht sum,
    separate safe high ((mul_comm _ _).trans prod) bp w ap res ht (by rw [add_comm (B:ℤ)];exact sum)⟩

theorem odd_twenty_seven (safe : Safe) {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬ V∣B^27 ∧ ¬ B∣V^27 := by
  obtain ⟨high,lo,V,B,t,mid,c,prod,v,tl,w⟩ :=
    center_factors hx lt same l m r gap cap
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,_,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same l mid r gap par e
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨res,_,_⟩ := divisor_data hx lt same l mid r gap par e
  refine ⟨V,B,mid,c,separated_twenty_seven safe (s:=(s:ℤ)) (t:=(t:ℤ)) high
    (by omega) (by omega) (by omega) prod ?_ ?_ a res ?_⟩ <;> push_cast
  · exact v
  · exact w
  · exact e

#print axioms no_parameter_power
#print axioms odd_twenty_seven
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
