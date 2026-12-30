import Three.BeneluxWideBarrier
import Three.BeneluxLastEndpoints

/-!
# Separating the two complementary factors in the odd case

Their gcd divides the auxiliary parameter A. Each would therefore
divide A¹⁷ if it divided the nineteenth power of the other.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

theorem common_parameter {X V B : ℕ} {A : ℤ} (prod : V*B=X^8)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) :
    (↑(V.gcd B):ℤ) ∣ A := by
  let g := V.gcd B
  have gd : g ∣ X^4 := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    rw [←pow_mul,show 4*2=8 by decide,←prod,sq g]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have a : (g:ℤ)∣(X:ℤ)^4 := by exact_mod_cast gd
  have b : (g:ℤ)∣(V:ℤ)+B := by
    exact_mod_cast dvd_add (Nat.gcd_dvd_left V B) (Nat.gcd_dvd_right V B)
  have c : (g:ℤ)∣A*((X:ℤ)^2-1)^2 :=
    (dvd_add_right (dvd_mul_of_dvd_right a 8)).mp (sum ▸ dvd_mul_of_dvd_right b 4)
  convert dvd_sub (dvd_mul_of_dvd_left c (1+2*(X:ℤ)^2))
    (dvd_mul_of_dvd_left a (A*(2*(X:ℤ)^2-3))) using 1
  ring

namespace Fifth

theorem no_nineteenth {A X V s : ℤ} (ap : 129≤A) (res : A%8=1)
    (ht : 210*A^5<32768*X^2) (low : 4*X^4≤(A+8)*V) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V) :
    ¬ V ∣ A^19 := by
  intro dvd
  have pos : 0<A := by omega
  have h : (2*X^2+2-s)^2∣(A^10)^2 := by
    rw [e,←pow_mul,show 10*2=19+1 by decide,pow_succ']
    exact mul_dvd_mul_left A dvd
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  have kv : k^2*V=A^19 := by
    have g := congrArg (fun u : ℤ => u^2) hk
    rw [mul_pow,e] at g
    apply mul_left_cancel₀ pos.ne'
    linarith only [g]
  have lim : |k|≤81*A^5 := by
    by_contra! bad
    have p := pow_le_pow_left₀ (by positivity) bad.le 2
    rw [sq_abs] at p
    have a := parameter_ninth_lower ap ht low vp
    linarith only [mul_lt_mul_of_pos_right a (show 0<A^10 by positivity),
      mul_le_mul_of_nonneg_right p vp.le,kv]
  have id : (4*k*X^2-A^10)^2=A^10*(A^10+16*A^9-8*k) := by
    linarith only [congrArg (fun a : ℤ => 8*k^2*a) v,
      congrArg (fun a : ℤ => 8*k*(X^2-1)*a) hk,kv]
  have dv : (A^5)^2∣(4*k*X^2-A^10)^2 := by
    rw [id,←pow_mul]
    exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  apply no_quotient (z:=z) ap res lim (by rw [hk];exact dvd_mul_left _ _)
  rw [hz,mul_pow,←pow_mul] at id
  exact mul_left_cancel₀ (by positivity : A^10≠0) id

end Fifth

private theorem separate {X V B : ℕ} {A s : ℤ} (high : 1000≤X)
    (prod : V*B=X^8) (vp : 0<V) (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (ht : 210*A^5<32768*(X:ℤ)^2)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) :
    ¬ V∣B^19 := by
  have h : 1<(X:ℤ)^2 := by
    have x : 1000≤(X:ℤ) := by omega
    nlinarith only [x]
  have pr : (V:ℤ)*B=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  have e := (pair_criterion h (by omega) pr v (A:=A)).mpr (by rw [←pow_mul];exact sum)
  have upper : 4*(B:ℤ)≤(A+8)*(X:ℤ)^4 := by
    have u := pow_le_pow_left₀ (by omega : 0≤(X:ℤ)^2-1)
      (by omega : (X:ℤ)^2-1≤(X:ℤ)^2) 2
    linarith only [sum,show 0<(V:ℤ) by omega,mul_le_mul_of_nonneg_left u (by omega : 0≤A)]
  have low : 4*(X:ℤ)^4≤(A+8)*V := by
    have x : 0<(X:ℤ) := by omega
    apply le_of_mul_le_mul_right _ (by positivity : 0<(X:ℤ)^4)
    linarith only [pr,mul_le_mul_of_nonneg_left upper (show 0≤(V:ℤ) by omega)]
  have d := common_parameter prod sum
  intro dv
  apply Fifth.no_nineteenth ap res ht low (by omega) v e
  exact dvd_trans (by exact_mod_cast gcd_power (by decide : 0<19) dv :
    (V:ℤ) ∣ (↑(V.gcd B):ℤ)^19) (pow_dvd_pow_of_dvd d 19)

theorem separated_nineteen {X V B : ℕ} {s t A : ℤ} (high : 1000≤X)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1)) (w : 2*(B:ℤ)=2+t*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*(X:ℤ)^2+2-s)^2=A*V) :
    (¬ V∣B^19) ∧ (¬ B∣V^19) := by
  have pos : 0<X := by omega
  have vp : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
  have bp : 0<B := Nat.pos_of_mul_pos_left (prod ▸ (by positivity : 0<X^8))
  have xp : 1<X^2 := by nlinarith
  have pr : (V:ℤ)*B=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  have h : 1<(X:ℤ)^2 := by exact_mod_cast xp
  have sum := (pair_criterion h (by omega) pr v).mp e
  rw [←pow_mul,show 2*2=4 by decide] at sum
  have ht := (odd_heights (by omega) (by omega) (by omega) lo tl par pr v w ap res e).1
  exact ⟨separate high prod vp v ap res ht sum,
    separate high ((mul_comm _ _).trans prod) bp w ap res ht (by rw [add_comm (B:ℤ)];exact sum)⟩

theorem odd_nineteen {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬ V∣B^19 ∧ ¬ B∣V^19 := by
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
  refine ⟨V,B,mid,c,separated_nineteen (s:=(s:ℤ)) (t:=(t:ℤ)) high
    (by omega) (by omega) (by omega) prod ?_ ?_ a res ?_⟩ <;> push_cast
  · exact v
  · exact w
  · exact e

theorem separated_pair {X V B : ℕ} {s t A : ℤ} (high : 1000≤X)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1)) (w : 2*(B:ℤ)=2+t*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*(X:ℤ)^2+2-s)^2=A*V) :
    (¬ V∣B^17) ∧ (¬ B∣V^17) := by
  obtain ⟨a,b⟩ := separated_nineteen high lo tl par prod v w ap res e
  exact ⟨fun g => a (g.trans (pow_dvd_pow _ (by decide))),
    fun g => b (g.trans (pow_dvd_pow _ (by decide)))⟩

theorem odd_separated {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬ V∣B^17 ∧ ¬ B∣V^17 := by
  obtain ⟨V,B,u,w,a,b⟩ := odd_nineteen hx lt same l m r gap par cap
  exact ⟨V,B,u,w,fun g => a (g.trans (pow_dvd_pow _ (by decide))),
    fun g => b (g.trans (pow_dvd_pow _ (by decide)))⟩

#print axioms Fifth.no_nineteenth
#print axioms odd_nineteen
#print axioms common_parameter
#print axioms separated_pair
#print axioms odd_separated
end ErdosWoods.Three.Benelux.Dividing.Nine
