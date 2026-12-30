import Three.BeneluxMassEndpoint
import Three.BeneluxMassSmooth
import Three.BeneluxMassTable
import Three.BeneluxEvenRank
import Three.BeneluxRecipCentre

/-!
# A relative height inequality rules out the center ninth-power cap

For a triple with matching supports and all three divisibilities, suppose
that Y divides X⁹. The degree-fifteen estimate and the stated relative
height bound force X below 2²⁶. The even multiplier case has a much
larger lower bound for X. In the odd case the auxiliary divisor forces
the product of the endpoint quotients to have at most
three prime divisors. The binary alignment test excludes such close quotients.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000
namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine.Screen

theorem no_center_nine_of_height {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (height : (y+1)^5 < 2^147*(x+1)^18) : ¬y+1∣(x+1)^9 := by
  intro cap
  have start := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have low := (Dividing.window15_tight hx lt same l m r gap cap).2.1
  obtain ⟨top,hi⟩ := height_box low height
  have odd : s%2=1 := by
    by_contra! bad
    rcases even_multiplier_cases hx lt same l m r cap gap (by omega) with
      ⟨_,big,_⟩ | ⟨big,_⟩ <;> omega
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ := Dividing.center_factors hx lt same l m r gap cap
  obtain ⟨U,hU⟩ := l
  obtain ⟨W,hW⟩ := r
  obtain ⟨large,n,np,ns,dv⟩ := odd_bound hx lt same hU mid hW gap high lo prod v tl w odd top
  obtain ⟨wp,uw,close,up,cp⟩ := endpoint_box hx lt same hU hW gap large hi
  obtain ⟨p,q,hp,hq,test,cover⟩ := covered np ns
  apply scan_sound hp hq test wp uw close up cp
  intro d prime dd
  rcases Dividing.Nine.Screen.endpoint_primes hx lt same hU hW dv d prime dd with e|dn
  · exact .inl e
  exact cover d prime dn

theorem center_jump_nine_of_height {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (height : (y+1)^5 < 2^147*(x+1)^18) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 9*(x+1).factorization p < (y+1).factorization p :=
  high_factor (by omega) (by omega) (same 1 (by decide))
    (no_center_nine_of_height hx lt same l m r height)

#print axioms no_center_nine_of_height
#print axioms center_jump_nine_of_height
end ErdosWoods.Three.Benelux.Shared
