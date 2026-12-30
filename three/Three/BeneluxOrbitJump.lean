import Three.BeneluxOrbitHeight
import Three.BeneluxTraceMixed
import Three.BeneluxTraceCenter

/-! # Consequences of the new restrictions on the orbit through zero -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 500
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Vieta

private theorem compare {Z n D a : ℕ} (zp : 0<Z) (low : D≤Z) (exp : a≤1+4*n)
    (large : 2^3196<D^a) (gap : 4^453<D^(2*a-453)) (pos : 453≤2*a) :
    2^3196<Z^(1+4*n) ∧ (4*Z-25)^453<(Z^(1+4*n))^2 := by
  have left := Nat.pow_le_pow_right zp exp
  refine ⟨large.trans_le ((Nat.pow_le_pow_left low _).trans left),?_⟩
  calc
    _ ≤ (4*Z)^453 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ < (Z^a)^2 := by
      rw [mul_pow,←pow_mul,mul_comm a 2,←Nat.sub_add_cancel pos,pow_add]
      exact Nat.mul_lt_mul_of_pos_right (gap.trans_le (Nat.pow_le_pow_left low _)) (Nat.pow_pos zp)
    _ ≤ _ := Nat.pow_le_pow_left left 2

theorem Trace.parameters {X V W : ℕ} (tr : Trace X V W) (eight : 8∣X) :
    ∃ Z n : ℕ, 0<Z ∧ 16∣Z ∧ V+W=2*X^4+Z*(X^2-1)^2 ∧
      66≤n ∧ ¬8∣n+1 ∧ ¬9∣n+1 ∧ ¬21∣n+1 ∧ ¬33∣n+1 ∧ ¬49∣n+1 ∧
      ((∀ p : ℕ, p.Prime → p∣n+1 → p∣Z) ∧
       (if 4∣n+1 then 8 else if 2∣n+1 then 7 else 6) ≤ X.primeFactors.card ∧
       (let k := if 2∣n+1 then (n+1)/2 else if 4∣n then n+1 else 2*n+1
        Z < 5*(k/4+1)*4^(k/4)) ∧
       (n+1).primeFactorsList.length≤3 ∧
       (n+1∣Z ∨ ∃ p : ℕ, p.Prime ∧ n+1=p^3) ∧
       (2∣n+1 → ∃ p : ℕ, 41<p ∧ p.Prime ∧ p∣Z ∧ (n+1=2*p ∨ n+1=4*p)) ∧
       (Odd (n+1) → (n+1).Prime ∨
         (∃ p q : ℕ, n+1=p*q ∧ p.Prime ∧ q.Prime ∧ p≤q ∧ p%4=3) ∨
         (∃ p q r : ℕ, n+1=p*q*r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p≤q ∧ q≤r ∧
           p%4=3 ∧ q%4=3 ∧ r < 2*(p*q/4)+3 ∧ Z^2 < 2^(p+1) ∧ 23≤p ∧
           (n+1∣Z → 47≤p) ∧ (47≤p ∨ n+1=p^3))) ∧
       (∀ p : ℕ, p.Prime → ¬p^4∣2*n+1) ∧
       (∀ p : ℕ, p.Prime → p^2∣2*n+1 → 2*n+1<p^4) ∧
       (4≤(2*n+1).primeFactorsList.length →
         ∃ p m r : ℕ, 2*n+1=p*(r*m) ∧ p=(2*n+1).minFac ∧ p.Prime ∧ r.Prime ∧
           p%4=3 ∧ 2≤m.primeFactorsList.length ∧
           ∀ q, q.Prime → q∣m → p<q ∧ q≤r ∧ q%8=1 ∧ (p*q)^2≤2*n+1) ∧
       (5≤(2*n+1).primeFactorsList.length →
         ∃ p q v : ℕ, 2*n+1=p*v ∧ p=(2*n+1).minFac ∧ q=v.minFac ∧
           p%4=3 ∧ p<q ∧ q%8=1 ∧ (p∣q-1 ∨ p∣q+1) ∧ 6*p≤q+1 ∧
           p*(6*p-1)^4 ≤ 2*n+1)) ∧
      (∀ p : ℕ, p.Prime → p∣n+1 → p≠2 → p≤41 → ¬2∣n+1 ∧ p∣Z ∧ p%4=3) ∧
      (¬5∣2*n+1 ∧ ¬13∣2*n+1 ∧ ¬29∣2*n+1 ∧ ¬37∣2*n+1) ∧
      (¬9∣2*n+1 ∧ ¬21∣2*n+1 ∧ ¬33∣2*n+1 ∧ ¬49∣2*n+1) ∧
      IsSquare (Z*(n+1)) ∧ IsSquare (V*(n+1)) ∧ IsSquare (W*(n+1)) ∧
      2^3196<Z^(1+4*n) ∧ (4*Z-25)^453<(Z^(1+4*n))^2 ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤W := by
  obtain ⟨Z,n,z,d,_,_,_,sum,idx,e,cl,a,b,pr,l,r⟩ := tr.indices eight
  obtain ⟨_,_,R,_,_,_,_,_,_,sq,_⟩ := trace_squares (by omega) (by omega) pr
  have test := orbit_test (by omega) (by omega) (by exact_mod_cast eight) pr sq
  have h := test.height idx e cl sq
  obtain ⟨f,g,i,j⟩ := test.forbidden
  have bound : 2^3196<Z^(1+4*n) ∧ (4*Z-25)^453<(Z^(1+4*n))^2 := by
    rcases h with ⟨t,u⟩|⟨t,u⟩|t
    · exact compare (a:=265) z u (by omega) (by decide +kernel) (by decide +kernel) (by decide)
    · exact compare (a:=341) z u (by omega) (by decide +kernel) (by decide +kernel) (by decide)
    exact compare (a:=801) z (Nat.le_of_dvd z d) (by omega)
      (by decide +kernel) (by decide +kernel) (by decide)
  refine ⟨Z,n,z,d,sum,by omega,e,f,g,i,j,?_,?_,orbit_other test.high test.ev idx sq,
    orbit_other_composite test.high test.ev idx sq,cl,a,b,bound.1,bound.2,l,r⟩
  · have st := orbit_stride z (by omega) (by exact_mod_cast eight) pr sq
    have big : 5≤n+1 := by omega
    refine ⟨fun _ hp dp => st.support hp dp,trace_center_count z (by omega) (by omega) eight pr,
      st.exp_parameter (by omega) e sq,st.length_le big e,st.dvd_or_cube big e,
      st.even_shape big e,?_,fun _ hp => st.no_fourth big e sq hp,
      fun _ hp dv => lt_of_not_ge (st.no_small_square big e sq hp dv),
      st.other_middle big e sq,st.other_long big e sq⟩
    intro odd
    rcases st.odd_shape (by omega) odd with h|h|⟨p,q,t,eq,hp,hq,ht,pq,qt,cp,cq,low⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr ⟨p,q,t,eq,hp,hq,ht,pq,qt,cp,cq,low,st.triple eq odd hp pq qt cp cq⟩)
  intro p hp dp ne low
  exact_mod_cast test.small_prime hp dp ne low

#print axioms Trace.parameters
end ErdosWoods.Three.Benelux.Dividing.Nine
