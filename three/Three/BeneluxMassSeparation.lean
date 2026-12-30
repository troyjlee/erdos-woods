import Three.BeneluxMassCaps

/-! # Prime exponent separation at two explicit center heights -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 8000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared

private theorem even_excludes {V B : ℕ} (vp : 1<V) (g : (V.gcd B)^105≤V) : ¬ V∣B^35 := by
  intro dv
  have gp := Nat.gcd_pos_of_pos_left B (show 0<V by omega)
  have lim := Nat.le_of_dvd (Nat.pow_pos gp) (gcd_power (by decide) dv)
  by_cases one : V.gcd B=1
  · rw [one,one_pow] at lim
    omega
  exact (Nat.pow_lt_pow_right (by omega : 1<V.gcd B) (by decide : 35<105)).not_ge (g.trans lim)

theorem caps {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
      (2^268≤x+1 → ¬V∣B^31 ∧ ¬B∣V^31) ∧ (2^5429≤x+1 → ¬V∣B^35 ∧ ¬B∣V^35) := by
  have start := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨high,lo,V,B,t,mid,c,prod,v,tl,w⟩ := center_factors hx lt same l m r gap cap
  have xp : 1<(x+1)^2 := by nlinarith
  refine ⟨V,B,mid,c,?_⟩
  rcases Nat.even_or_odd s with ev|od
  · have g := even_gcd hx lt same l mid r gap ev c prod
    have a := even_excludes (by
      have := Nat.mul_le_mul_right ((x+1)^2-1) lo
      omega : 1<V) g.1
    have b := even_excludes (B:=V) (by
      have := Nat.mul_le_mul_right ((x+1)^2-1) tl
      omega : 1<B) (by rw [Nat.gcd_comm];exact g.2)
    exact ⟨fun _ => ⟨fun d => a (d.trans (pow_dvd_pow _ (by decide))),
      fun d => b (d.trans (pow_dvd_pow _ (by decide)))⟩,fun _ => ⟨a,b⟩⟩
  obtain ⟨A,ap,res,h,sum⟩ := odd_data hx lt same l mid r gap high lo prod v tl w (Nat.odd_iff.mp od)
  have xo : ¬2∣x+1 := by
    intro d
    have a := Nat.mul_sub_left_distrib s ((x+1)^2) 1
    rw [mul_one] at a
    have b := dvd_mul_of_dvd_right (dvd_pow d (by decide : 2≠0)) s
    have c := Nat.odd_iff.mp od
    have g := Nat.mul_le_mul_left s xp.le
    omega
  zify [xp.le] at v w
  have a := bounds (A:=A) (s:=(s:ℤ)) high prod (by push_cast;exact v) ap res
    (by push_cast;exact h) (by push_cast;exact sum) xo
  have b := bounds (A:=A) (s:=(t:ℤ)) high ((mul_comm _ _).trans prod) (by push_cast;exact w)
    ap res (by push_cast;exact h) (by push_cast;rw [add_comm (B:ℤ)];exact sum) xo
  exact ⟨fun p => ⟨fun d => p.not_gt (a.1 d),fun d => p.not_gt (b.1 d)⟩,
    fun p => ⟨fun d => p.not_gt (a.2 d),fun d => p.not_gt (b.2 d)⟩⟩

private theorem jump {V B n : ℕ} (vp : 0<V) (bp : 0<B) (nd : ¬V∣B^n) :
    ∃ p : ℕ, p.Prime ∧ n*B.factorization p < V.factorization p := by
  by_contra! all
  apply nd
  rw [←Nat.factorization_le_iff_dvd vp.ne' (Nat.pow_pos bp).ne',Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p.Prime
  · exact all p h
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

theorem separate {X Y V B n : ℕ} (xp : 0<X) (yp : 0<Y)
    (mid : Y=X*V) (cap : X^9=Y*B) (np : 1≤n) (a : ¬V∣B^n ∧ ¬B∣V^n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣X ∧ q∣X ∧
      (9*n+1)*X.factorization p < (n+1)*Y.factorization p ∧
      (n+1)*Y.factorization q < (n+9)*X.factorization q := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (mid ▸ yp)
  have bp : 0<B := Nat.pos_of_mul_pos_left (cap ▸ (by positivity : 0<X^9))
  obtain ⟨p,hp,h⟩ := jump vp bp a.1
  obtain ⟨q,hq,k⟩ := jump bp vp a.2
  have id (i : ℕ) : Y.factorization i=X.factorization i+V.factorization i ∧
      9*X.factorization i=Y.factorization i+B.factorization i := by
    constructor
    · rw [mid,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply]
    have e := congrArg (fun u : ℕ => u.factorization i) cap
    rw [Nat.factorization_pow,Nat.factorization_mul yp.ne' bp.ne',Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul] at e
    exact e
  have hp' := id p
  have hq' := id q
  have ne : p≠q := by
    rintro rfl
    have := Nat.le_mul_of_pos_left (B.factorization p) (show 0<n from np)
    have := Nat.le_mul_of_pos_left (V.factorization p) (show 0<n from np)
    omega
  refine ⟨p,q,hp,hq,ne,?_,?_,?_,?_⟩
  · by_contra bad
    have := Nat.factorization_eq_zero_of_not_dvd bad
    omega
  · by_contra bad
    have := Nat.factorization_eq_zero_of_not_dvd bad
    omega
  · linarith only [h,hp'.1,congrArg (fun t : ℕ => n*t) hp'.2]
  linarith only [k,hq'.2,congrArg (fun t : ℕ => n*t) hq'.1]

end ErdosWoods.Three.Benelux.Dividing.Nine.Mass

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine.Mass

theorem center_separated_35 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (big : 2^268≤x+1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      35*(x+1).factorization p < 4*(y+1).factorization p ∧
      4*(y+1).factorization q < 5*(x+1).factorization q := by
  obtain ⟨V,B,u,v,a,_⟩ := caps hx lt same l m r cap
  obtain ⟨p,q,hp,hq,ne,dp,dq,pv,qv⟩ := separate (by omega) (by omega) u v (by decide) (a big)
  exact ⟨p,q,hp,hq,ne,dp,dq,by omega,by omega⟩

theorem center_separated_79 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (big : 2^5429≤x+1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      79*(x+1).factorization p < 9*(y+1).factorization p ∧
      9*(y+1).factorization q < 11*(x+1).factorization q := by
  obtain ⟨V,B,u,v,_,b⟩ := caps hx lt same l m r cap
  obtain ⟨p,q,hp,hq,ne,dp,dq,pv,qv⟩ := separate (by omega) (by omega) u v (by decide) (b big)
  exact ⟨p,q,hp,hq,ne,dp,dq,by omega,by omega⟩

#print axioms center_separated_35
#print axioms center_separated_79
end ErdosWoods.Three.Benelux.Shared
