import Match.RadicalShort
import Match.ExcessNear

/-! # Near multiples force tenfold growth away from a prescribed prime -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 3600
namespace ErdosWoods.Three
open Benelux

open private near_mod from Match.ExcessNear

theorem match_weighted_near {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    let P := highPart (x+1) (y+1)
    let T := P/p^(P.factorization p)
    (x+1)^5<2^1455*(c^2*F)^18*T^6 ∨ (x+1)^2<2^158*((t+1)*c^2)^5 := by
  intro E F P T
  by_cases small : (x+1)^5<2^1455*(c^2*F)^18*T^6
  · exact .inl small
  right
  have pos : 0<(↑(c^2):ℤ) := by positivity
  have one : 1≤(p^e)^2 := Nat.pow_pos (Nat.pow_pos hp.pos)
  have rel : (1:ℤ)*(↑L:ℤ)^2 ≡ (↑(c^2):ℤ) [ZMOD ↑(p^k)] := by
    rw [one_mul,←Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr (near_mod neighbor)
  obtain ⟨s,lo,_,bound,joint⟩ := match_weighted_short lt same div hp ep center
    (by decide : 0<1) one (A:=c^2) (a:=(↑(c^2):ℤ)) (by omega) le_rfl rel (le_of_not_gt small)
  have l : L≤(t+1)*(s*c^2) := by
    have u := Nat.mul_le_mul_left t bound.le
    have v := (Nat.le_self_pow (by decide : 2≠0) c).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<s))
    rw [add_mul,one_mul]
    omega
  have ub : x+1≤s*p^e*((t+1)*c^2) := by
    calc
      _ = p^e*L := center
      _ ≤ p^e*((t+1)*(s*c^2)) := Nat.mul_le_mul_left _ l
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_right (a:=(x+1)^3)
  calc
    _ = (x+1)^5 := by ring
    _ ≤ (s*p^e*((t+1)*c^2))^5 := Nat.pow_le_pow_left ub _
    _ = (s*p^e)^5*((t+1)*c^2)^5 := by rw [mul_pow]
    _ < 2^158*(x+1)^3*((t+1)*c^2)^5 := Nat.mul_lt_mul_of_pos_right joint (by positivity)
    _ = _ := by ring

theorem match_weighted_near_bounded {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k)
    (size : t<2^84) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    let P := highPart (x+1) (y+1)
    let T := P/p^(P.factorization p)
    (x+1)^5<2^1455*(c^2*F)^18*T^6 := by
  intro E F P T
  rcases match_weighted_near lt same div hp ep cp center neighbor with h|h
  · exact h
  have es : 0<E := tenExcess_pos (by omega)
  have fp : 0<F := Nat.pos_of_mul_pos_right
    (show 0<F*p^(E.factorization p) by
      unfold F
      rw [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization es.ne').mpr le_rfl)]
      exact es)
  have ps : 0<P := highPart_pos _ _
  have tp : 0<T := Nat.pos_of_mul_pos_right
    (show 0<T*p^(P.factorization p) by
      unfold T
      rw [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization ps.ne').mpr le_rfl)]
      exact ps)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  calc
    _ = ((x+1)^2)^5 := by ring
    _ < (2^158*((t+1)*c^2)^5)^5 := Nat.pow_lt_pow_left h (by decide)
    _ ≤ (2^158*(2^84*c^2)^5)^5 := by gcongr;omega
    _ = 2^2890*c^50 := by ring
    _ ≤ (2^1455)^2*(c^2*F)^36 := Nat.mul_le_mul (by rw [←pow_mul];decide +kernel)
      ((Nat.pow_le_pow_right cp (by decide : 50≤2*36)).trans
        (by rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fp) _))
    _ = (2^1455*(c^2*F)^18)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos tp)) _

theorem match_weighted_away {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k)
    (size : t<2^84)
    (big : 2^1455*c^36≤(x+1)^5) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧
      10*(x+1).factorization q ≤ (y+1).factorization q := by
  let E := tenExcess (x+1) (y+1)
  let P := highPart (x+1) (y+1)
  by_cases h : E/p^(E.factorization p)=1
  · have z := match_weighted_near_bounded lt same div hp ep cp center neighbor size
    change (x+1)^5<2^1455*(c^2*(E/p^(E.factorization p)))^18*(P/p^(P.factorization p))^6 at z
    have u : P/p^(P.factorization p)≠1 := by
      intro eq
      rw [h,eq,mul_one,one_pow,mul_one,←pow_mul] at z
      exact z.not_ge big
    have pp : 0<P := highPart_pos _ _
    have d := (hp.pow_dvd_iff_le_factorization pp.ne').mpr (le_refl (P.factorization p))
    obtain ⟨q,hq,f⟩ := Nat.exists_prime_and_dvd u
    have qn : q≠p := by
      rintro rfl
      have tp : 0<P/q^(P.factorization q) := Nat.div_pos (Nat.le_of_dvd pp d) (Nat.pow_pos hq.pos)
      have l := hq.factorization_pos_of_dvd tp.ne' f
      rw [Nat.factorization_div d,Finsupp.tsub_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul,hq.factorization_self,mul_one] at l
      omega
    exact ⟨q,hq,qn,(highPart_prime_iff (by omega : 0<x+1) hq).mp
      (f.trans (Nat.div_dvd_of_dvd d))⟩
  obtain ⟨q,hq,ne,d,sel⟩ := SinglePrime.other same hp h
  exact ⟨q,hq,ne,d,sel.le⟩

#print axioms match_weighted_away
#print axioms match_weighted_near
#print axioms match_weighted_near_bounded
end ErdosWoods.Three
