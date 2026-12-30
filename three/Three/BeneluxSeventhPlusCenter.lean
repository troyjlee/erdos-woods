import Three.BeneluxSeventhFull
import Three.BeneluxSeventhPlus

/-! # Sharper oriented thresholds for the center

The higher of the two complementary factors cannot divide the 27th power
of the other. This strengthens one side of the two-prime conclusion and
gives an unconditional spread greater than 674/91 under the ninth-power cap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Shared

private theorem exceeds27 {V B : ℕ} (vp : 0<V) (bp : 0<B) (nd : ¬V∣B^27) :
    ∃ p : ℕ, p.Prime ∧ 27*B.factorization p < V.factorization p := by
  by_contra! all
  apply nd
  rw [←Nat.factorization_le_iff_dvd vp.ne' (Nat.pow_pos bp).ne',Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p.Prime
  · exact all p h
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

private theorem oriented27 {X Y V B : ℕ} (xp : 0<X) (yp : 0<Y)
    (mid : Y=X*V) (cap : X^9=Y*B) (a : B≤V → ¬V∣B^27) (b : V≤B → ¬B∣V^27) :
    (X^5≤Y → ∃ p : ℕ, p.Prime ∧ p∣X ∧ 61*X.factorization p < 7*Y.factorization p) ∧
    (Y≤X^5 → ∃ q : ℕ, q.Prime ∧ q∣X ∧ 7*Y.factorization q < 9*X.factorization q) := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (mid ▸ yp)
  have bp : 0<B := Nat.pos_of_mul_pos_left (cap ▸ (by positivity : 0<X^9))
  have id (i : ℕ) : Y.factorization i=X.factorization i+V.factorization i ∧
      9*X.factorization i=Y.factorization i+B.factorization i := by
    constructor
    · rw [mid,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply]
    have e := congrArg (fun u : ℕ => u.factorization i) cap
    rw [Nat.factorization_pow,Nat.factorization_mul yp.ne' bp.ne',Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul] at e
    exact e
  have prod : Y*B=X^5*X^4 := by rw [←cap,←pow_add]
  constructor
  · intro high
    have left : B ≤ X^4 := Nat.le_of_mul_le_mul_left
      (by rw [prod];exact Nat.mul_le_mul_right _ high) yp
    have right : X^4 ≤ V := Nat.le_of_mul_le_mul_left
      (by rw [←pow_succ',←mid];exact high) xp
    obtain ⟨p,pr,h⟩ := exceeds27 vp bp (a (left.trans right))
    have t := id p
    refine ⟨p,pr,?_,by omega⟩
    by_contra miss
    have := Nat.factorization_eq_zero_of_not_dvd miss
    omega
  intro low
  have left : V ≤ X^4 := Nat.le_of_mul_le_mul_left
    (by rw [←pow_succ',←mid];exact low) xp
  have right : X^4 ≤ B := Nat.le_of_mul_le_mul_left
    (by rw [prod];exact Nat.mul_le_mul_right _ low) yp
  obtain ⟨q,pr,h⟩ := exceeds27 bp vp (b (left.trans right))
  have t := id q
  refine ⟨q,pr,?_,by omega⟩
  by_contra miss
  have := Nat.factorization_eq_zero_of_not_dvd miss
  omega

theorem center_oriented_61 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ((x+1)^5≤y+1 → ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      61*(x+1).factorization p < 7*(y+1).factorization p) ∧
    (y+1≤(x+1)^5 → ∃ q : ℕ, q.Prime ∧ q∣x+1 ∧
      7*(y+1).factorization q < 9*(x+1).factorization q) := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rcases Nat.even_or_odd s with even|odd
  · obtain ⟨p,q,hp,hq,_,dp,dq,a,b⟩ := center_extremes hx lt same l m r gap even cap
    have := hp.factorization_pos_of_dvd (by omega : x+1≠0) dp
    have := hq.factorization_pos_of_dvd (by omega : x+1≠0) dq
    exact ⟨fun _ => ⟨p,hp,dp,by omega⟩,fun _ => ⟨q,hq,dq,by omega⟩⟩
  obtain ⟨V,B,u,v,a,b⟩ :=
    Dividing.Nine.Seventh.Plus.odd_twenty_seven Dividing.Nine.Seventh.safe hx lt same l m r gap (Nat.odd_iff.mp odd) cap
  exact oriented27 (by omega) (by omega) u v a b

theorem center_straddle_61 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      113*(x+1).factorization p < 13*(y+1).factorization p ∧
      13*(y+1).factorization q < 17*(x+1).factorization q ∧
      ((x+1)^5≤y+1 → 61*(x+1).factorization p < 7*(y+1).factorization p) ∧
      (y+1≤(x+1)^5 → 7*(y+1).factorization q < 9*(x+1).factorization q) := by
  obtain ⟨u,v,hu,hv,_,du,dv,hi,lo⟩ := center_separated_113 hx lt same l m r cap
  obtain ⟨a,b⟩ := center_oriented_61 hx lt same l m r cap
  have first : ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      113*(x+1).factorization p < 13*(y+1).factorization p ∧
      ((x+1)^5≤y+1 → 61*(x+1).factorization p < 7*(y+1).factorization p) := by
    by_cases g : (x+1)^5≤y+1
    · obtain ⟨p,hp,d,h⟩ := a g
      exact ⟨p,hp,d,by omega,fun _ => h⟩
    exact ⟨u,hu,du,hi,fun k => (g k).elim⟩
  have last : ∃ q : ℕ, q.Prime ∧ q∣x+1 ∧
      13*(y+1).factorization q < 17*(x+1).factorization q ∧
      (y+1≤(x+1)^5 → 7*(y+1).factorization q < 9*(x+1).factorization q) := by
    by_cases g : y+1≤(x+1)^5
    · obtain ⟨q,hq,d,h⟩ := b g
      exact ⟨q,hq,d,by omega,fun _ => h⟩
    exact ⟨v,hv,dv,lo,fun k => (g k).elim⟩
  obtain ⟨p,hp,dp,i,j⟩ := first
  obtain ⟨q,hq,dq,k,w⟩ := last
  exact ⟨p,q,hp,hq,by rintro rfl;omega,dp,dq,i,k,j,w⟩

theorem center_spread_674 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      674*(x+1).factorization p*(x+1).factorization q +
      91*(x+1).factorization p*(y+1).factorization q <
      91*(y+1).factorization p*(x+1).factorization q := by
  obtain ⟨p,q,hp,hq,ne,dp,dq,a,b,c,d⟩ := center_straddle_61 hx lt same l m r cap
  have ep := hp.factorization_pos_of_dvd (by omega : x+1≠0) dp
  have eq := hq.factorization_pos_of_dvd (by omega : x+1≠0) dq
  refine ⟨p,q,hp,hq,ne,dp,dq,?_⟩
  rcases le_total ((x+1)^5) (y+1) with high|low
  · linarith only [Nat.mul_lt_mul_of_pos_right (c high) eq,Nat.mul_lt_mul_of_pos_left b ep]
  linarith only [Nat.mul_lt_mul_of_pos_right a eq,Nat.mul_lt_mul_of_pos_left (d low) ep]

theorem no_center_pair_61 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) :
    ¬ ((y+1)^7∣(x+1)^61 ∧ (x+1)^9∣(y+1)^7) := by
  rintro ⟨high,low⟩
  have px : 0<x+1 := by omega
  have py : 0<y+1 := by omega
  have cap : y+1∣(x+1)^9 := (Nat.pow_dvd_pow_iff (by decide : 7≠0)).mp (by
    rw [←pow_mul]
    exact high.trans (pow_dvd_pow _ (by decide)))
  obtain ⟨a,b⟩ := center_oriented_61 hx lt same l m r cap
  rcases le_total ((x+1)^5) (y+1) with hi|lo
  · obtain ⟨p,_,_,u⟩ := a hi
    have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 7 py.ne') (pow_ne_zero 61 px.ne')).mpr high p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul] at h
    exact u.not_ge h
  obtain ⟨q,_,_,v⟩ := b lo
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 9 px.ne') (pow_ne_zero 7 py.ne')).mpr low q
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  exact v.not_ge h

#print axioms center_spread_674
#print axioms no_center_pair_61
#print axioms center_oriented_61
#print axioms center_straddle_61
end ErdosWoods.Three.Benelux.Shared
