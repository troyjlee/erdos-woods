import Three.BeneluxThirdSeparation
import Three.BeneluxCenterExtremes

/-! # The center exponent ratios exceed 26/3 and, under the cap, fall below 4/3 -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem exceeds {V B : ℕ} (vp : 0<V) (bp : 0<B) (nd : ¬V∣B^23) :
    ∃ p : ℕ, p.Prime ∧ 23*B.factorization p < V.factorization p := by
  by_contra! all
  apply nd
  rw [←Nat.factorization_le_iff_dvd vp.ne' (Nat.pow_pos bp).ne',Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p.Prime
  · exact all p h
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

private theorem straddle {X Y V B : ℕ} (xp : 0<X) (yp : 0<Y)
    (mid : Y=X*V) (cap : X^9=Y*B) (a : ¬V∣B^23) (b : ¬B∣V^23) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣X ∧ q∣X ∧
      26*X.factorization p < 3*Y.factorization p ∧
      3*Y.factorization q < 4*X.factorization q := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (mid ▸ yp)
  have bp : 0<B := Nat.pos_of_mul_pos_left (cap ▸ (by positivity : 0<X^9))
  obtain ⟨p,hp,h⟩ := exceeds vp bp a
  obtain ⟨q,hq,k⟩ := exceeds bp vp b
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
  have ne : p≠q := by rintro rfl;omega
  refine ⟨p,q,hp,hq,ne,?_,?_,by omega,by omega⟩
  · by_contra bad
    have := Nat.factorization_eq_zero_of_not_dvd bad
    omega
  by_contra bad
  have := Nat.factorization_eq_zero_of_not_dvd bad
  omega

theorem center_straddle_26 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      26*(x+1).factorization p < 3*(y+1).factorization p ∧
      3*(y+1).factorization q < 4*(x+1).factorization q := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rcases Nat.even_or_odd s with even|odd
  · obtain ⟨p,q,hp,hq,ne,dp,dq,a,b⟩ := center_extremes hx lt same l m r gap even cap
    have := hp.factorization_pos_of_dvd (by omega : x+1≠0) dp
    have := hq.factorization_pos_of_dvd (by omega : x+1≠0) dq
    exact ⟨p,q,hp,hq,ne,dp,dq,by omega,by omega⟩
  obtain ⟨V,B,u,v,a,b⟩ :=
    Dividing.Nine.Sixth.odd_twenty_three hx lt same l m r gap (Nat.odd_iff.mp odd) cap
  exact straddle (by omega) (by omega) u v a b

theorem no_center_26 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) : ¬(y+1)^3∣(x+1)^26 := by
  intro bad
  have px : 0<x+1 := by omega
  have py : 0<y+1 := by omega
  have cap : y+1∣(x+1)^9 := (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp (by
    rw [←pow_mul]
    exact bad.trans (pow_dvd_pow _ (by decide)))
  obtain ⟨p,_,_,_,_,_,_,high,_⟩ := center_straddle_26 hx lt same l m r cap
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 py.ne') (pow_ne_zero 26 px.ne')).mpr bad p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  omega

theorem center_low_4 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ¬(x+1)^4∣(y+1)^3 := by
  intro bad
  have px : 0<x+1 := by omega
  have py : 0<y+1 := by omega
  obtain ⟨_,q,_,_,_,_,_,_,low⟩ := center_straddle_26 hx lt same l m r cap
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 4 px.ne') (pow_ne_zero 3 py.ne')).mpr bad q
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  omega

theorem center_jump_26 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 26*(x+1).factorization p < 3*(y+1).factorization p := by
  by_cases cap : y+1∣(x+1)^9
  · obtain ⟨p,_,hp,_,_,dp,_,high,_⟩ := center_straddle_26 hx lt same l m r cap
    exact ⟨p,hp,dp,high⟩
  obtain ⟨p,hp,dp,high⟩ := high_factor (by omega) (by omega) (same 1 (by decide)) cap
  exact ⟨p,hp,dp,by omega⟩

theorem fourth_free_extremes {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (free : ∀ p : ℕ, p.Prime → ¬p^4∣x+1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p=9*(x+1).factorization p ∧
      (y+1).factorization q=(x+1).factorization q := by
  obtain ⟨p,q,hp,hq,ne,dp,dq,high,low⟩ := center_straddle_26 hx lt same l m r cap
  have px : 0<x+1 := by omega
  have py : 0<y+1 := by omega
  have small (u : ℕ) (hu : u.Prime) : (x+1).factorization u < 4 :=
    lt_of_not_ge (fun h => free u hu ((hu.pow_dvd_iff_le_factorization px.ne').mpr h))
  have lq := (Nat.factorization_le_iff_dvd px.ne' py.ne').mpr m q
  have up := (Nat.factorization_le_iff_dvd py.ne' (pow_ne_zero 9 px.ne')).mpr cap p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at up
  have sp := small p hp
  have sq := small q hq
  exact ⟨p,q,hp,hq,ne,dp,dq,by omega,by omega⟩

#print axioms fourth_free_extremes
#print axioms center_straddle_26
#print axioms no_center_26
#print axioms center_jump_26
#print axioms center_low_4
end ErdosWoods.Three.Benelux.Shared
