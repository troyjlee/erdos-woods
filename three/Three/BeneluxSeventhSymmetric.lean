import Three.BeneluxSeventhLimit
import Three.BeneluxSeventhSeparation
import Three.BeneluxThirdSeparation

/-!
# The smaller complementary factor at power 25

If one complementary factor divides the twenty-fifth power of the other,
the already proven exclusion at power 23 forces an odd prime with
exponents e and f satisfying 23 f < e ≤ 25 f and 8 ∣ e + f. In particular
e ≥ 100. The seventh-degree near-square test then forces both A ≥ 8192
and 350 X² < A⁷. The eighth recurrence step excludes this configuration.
-/

set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Shared

private theorem power100 {X V B : ℕ} {A : ℤ}
    (prod : V*B=X^8) (vp : 0<V) (bp : 0<B) (odd : A%8=1)
    (dv : V∣B^25) (da : (V:ℤ)∣A^25) (nd : ¬V∣B^23) :
    (3:ℤ)^100 ≤ V := by
  have ex : ∃ p : ℕ, p.Prime ∧ 23*B.factorization p < V.factorization p := by
    by_contra! all
    apply nd
    rw [←Nat.factorization_le_iff_dvd vp.ne' (Nat.pow_pos bp).ne',Nat.factorization_pow]
    intro p
    rw [Finsupp.smul_apply,smul_eq_mul]
    by_cases h : p.Prime
    · exact all p h
    rw [Nat.factorization_eq_zero_of_not_prime _ h]
    exact Nat.zero_le _
  obtain ⟨p,hp,h⟩ := ex
  have l := (Nat.factorization_le_iff_dvd vp.ne' (Nat.pow_pos bp).ne').mpr dv p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at l
  have f := congrArg (fun z : ℕ => z.factorization p) prod
  rw [Nat.factorization_mul vp.ne' bp.ne',Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at f
  have m : p^100∣V := (hp.pow_dvd_iff_le_factorization vp.ne').mpr (by omega)
  have g : 3≤p := by
    by_contra! bad
    have := hp.two_le
    have k : 2∣V := by rw [←show p=2 by omega];exact (dvd_pow_self p (by decide : 100≠0)).trans m
    have v := dvd_trans (by exact_mod_cast k : (2:ℤ)∣V) da
    have r := (show A ≡ 1 [ZMOD 8] from odd).pow 25
    rw [one_pow] at r
    have : A^25%8=1 := r
    omega
  exact_mod_cast (Nat.pow_le_pow_left g 100).trans (Nat.le_of_dvd vp m)

private theorem impossible (safe : Safe) {X V B : ℕ} {A s : ℤ} (high : 1000≤X)
    (prod : V*B=X^8) (vp : 0<V) (bp : 0<B) (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (nd : ¬V∣B^23)
    (ht : ∃ f g : ℤ, 7500<f ∧ 0<g ∧ g%2=1 ∧ Crossing A f g ∧ g<8*f+32768 ∧
      A*(f*g+16777216)=(g-4*f-16384)^2 ∧ A^6*(f-8)<8388608*(X:ℤ)^2)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) :
    ¬ V∣B^25 := by
  intro dv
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
  have da : (V:ℤ)∣A^25 := dvd_trans (by exact_mod_cast gcd_power (by decide : 0<25) dv :
    (V:ℤ) ∣ (↑(V.gcd B):ℤ)^25) (pow_dvd_pow_of_dvd d 25)
  have huge := power100 prod vp bp res dv da nd
  have bad : 182^2*(V:ℤ) ≤ A^13 := by
    by_contra! small
    have weak : A^13<2900^2*(V:ℤ) := by linarith only [small,show 0<(V:ℤ) by omega]
    exact no_parameter_power ap res weak (fun _ => small) (by omega) v e da
  have al : 8192≤A := by
    by_contra! small
    linarith only [bad,huge,pow_le_pow_left₀ (by omega : 0≤A) (show A≤8192 by omega) 13]
  have short : 350*(X:ℤ)^2 < A^7 := by
    by_contra! z
    have pa : 0<A := by omega
    have a := pow_le_pow_left₀ (by positivity) z 2
    have b := mul_le_mul_of_nonneg_left bad (show 0≤A+8 by omega)
    have c := mul_lt_mul_of_pos_right (show 350^2*(A+8)<4*182^2*A by omega)
      (show 0<A^13 by positivity)
    linarith only [a,b,c,low]
  obtain ⟨f,g,fp,gp,og,cross,gu,law,cost⟩ := ht
  exact limit safe al res short fp gp og cross gu law cost

theorem symm_factors (safe : Safe) {X V B : ℕ} {s t A : ℤ} (high : 1000≤X)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1)) (w : 2*(B:ℤ)=2+t*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*(X:ℤ)^2+2-s)^2=A*V) :
    ¬V∣B^25 ∧ ¬B∣V^25 := by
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
  obtain ⟨n₁,n₂⟩ := Sixth.separated_twenty_three high lo tl par prod v w ap res e
  have ht := two_steps (by omega) ul ap res parity sm law
  exact ⟨impossible safe high prod vp bp v ap res n₁ ht sum,
    impossible safe high ((mul_comm _ _).trans prod) bp vp w ap res n₂ ht (by rw [add_comm (B:ℤ)];exact sum)⟩

theorem odd_both (safe : Safe) {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧ ¬V∣B^25 ∧ ¬B∣V^25 := by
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
  refine ⟨V,B,mid,c,symm_factors safe (s:=(s:ℤ)) (t:=(t:ℤ)) high
    (by omega) (by omega) (by omega) prod ?_ ?_ a res ?_⟩ <;> push_cast
  · exact v
  · exact w
  · exact e

#print axioms odd_both
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
