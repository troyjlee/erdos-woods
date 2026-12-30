import Three.BeneluxSeventhSeparation
import Three.BeneluxThirdCenter

/-!
# A stronger center exponent in the direction of the larger factor

Writing X = x + 1 and Y = y + 1, the two complementary factors are
V = Y/X and B = X⁹/Y. Thus V ≥ B precisely for Y ≥ X⁵. In that
direction the seventh-degree estimate raises 26/3 to 113/13, while
for Y ≤ X⁵ it lowers 4/3 to 17/13 on the opposite side.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Shared

private theorem exceeds {V B : ℕ} (vp : 0<V) (bp : 0<B) (nd : ¬V∣B^25) :
    ∃ p : ℕ, p.Prime ∧ 25*B.factorization p < V.factorization p := by
  by_contra! all
  apply nd
  rw [←Nat.factorization_le_iff_dvd vp.ne' (Nat.pow_pos bp).ne',Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p.Prime
  · exact all p h
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

private theorem oriented {X Y V B : ℕ} (xp : 0<X) (yp : 0<Y)
    (mid : Y=X*V) (cap : X^9=Y*B) (a : B≤V → ¬V∣B^25) (b : V≤B → ¬B∣V^25) :
    (X^5≤Y → ∃ p : ℕ, p.Prime ∧ p∣X ∧ 113*X.factorization p < 13*Y.factorization p) ∧
    (Y≤X^5 → ∃ q : ℕ, q.Prime ∧ q∣X ∧ 13*Y.factorization q < 17*X.factorization q) := by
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
    obtain ⟨p,pr,h⟩ := exceeds vp bp (a (left.trans right))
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
  obtain ⟨q,pr,h⟩ := exceeds bp vp (b (left.trans right))
  have t := id q
  refine ⟨q,pr,?_,by omega⟩
  by_contra miss
  have := Nat.factorization_eq_zero_of_not_dvd miss
  omega

theorem center_oriented_113 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ((x+1)^5≤y+1 → ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      113*(x+1).factorization p < 13*(y+1).factorization p) ∧
    (y+1≤(x+1)^5 → ∃ q : ℕ, q.Prime ∧ q∣x+1 ∧
      13*(y+1).factorization q < 17*(x+1).factorization q) := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rcases Nat.even_or_odd s with even|odd
  · obtain ⟨p,q,hp,hq,_,dp,dq,a,b⟩ := center_extremes hx lt same l m r gap even cap
    have := hp.factorization_pos_of_dvd (by omega : x+1≠0) dp
    have := hq.factorization_pos_of_dvd (by omega : x+1≠0) dq
    exact ⟨fun _ => ⟨p,hp,dp,by omega⟩,fun _ => ⟨q,hq,dq,by omega⟩⟩
  obtain ⟨V,B,u,v,a,b⟩ :=
    Dividing.Nine.Seventh.odd_twenty_five hx lt same l m r gap (Nat.odd_iff.mp odd) cap
  exact oriented (by omega) (by omega) u v a b

theorem center_straddle_113 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      26*(x+1).factorization p < 3*(y+1).factorization p ∧
      3*(y+1).factorization q < 4*(x+1).factorization q ∧
      ((x+1)^5≤y+1 → 113*(x+1).factorization p < 13*(y+1).factorization p) ∧
      (y+1≤(x+1)^5 → 13*(y+1).factorization q < 17*(x+1).factorization q) := by
  obtain ⟨u,v,hu,hv,_,du,dv,hi,lo⟩ := center_straddle_26 hx lt same l m r cap
  obtain ⟨a,b⟩ := center_oriented_113 hx lt same l m r cap
  have first : ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧
      26*(x+1).factorization p < 3*(y+1).factorization p ∧
      ((x+1)^5≤y+1 → 113*(x+1).factorization p < 13*(y+1).factorization p) := by
    by_cases g : (x+1)^5≤y+1
    · obtain ⟨p,hp,d,h⟩ := a g
      exact ⟨p,hp,d,by omega,fun _ => h⟩
    exact ⟨u,hu,du,hi,fun k => (g k).elim⟩
  have last : ∃ q : ℕ, q.Prime ∧ q∣x+1 ∧
      3*(y+1).factorization q < 4*(x+1).factorization q ∧
      (y+1≤(x+1)^5 → 13*(y+1).factorization q < 17*(x+1).factorization q) := by
    by_cases g : y+1≤(x+1)^5
    · obtain ⟨q,hq,d,h⟩ := b g
      exact ⟨q,hq,d,by omega,fun _ => h⟩
    exact ⟨v,hv,dv,lo,fun k => (g k).elim⟩
  obtain ⟨p,hp,dp,i,j⟩ := first
  obtain ⟨q,hq,dq,k,w⟩ := last
  exact ⟨p,q,hp,hq,by rintro rfl;omega,dp,dq,i,k,j,w⟩

#print axioms center_oriented_113
#print axioms center_straddle_113
end ErdosWoods.Three.Benelux.Shared
