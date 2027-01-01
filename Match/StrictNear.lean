import Match.StrictShort
import Match.ExcessNear

/-! # Forcing a second prime strictly above ten near a prime-power multiple -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1600
namespace ErdosWoods.Three
open Benelux

open private near_mod from Match.ExcessNear

theorem match_strict_near {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    c^2*F≤51 → x+1<2^217*(c^2*F)^3 ∨ (x+1)^2<2^158*((t+1)*c^2)^5 := by
  intro E F small
  by_cases enough : x+1<2^217*(c^2*F)^3
  · exact .inl enough
  right
  have pos : 0<(↑(c^2):ℤ) := by positivity
  have one : 1≤(p^e)^2 := Nat.pow_pos (Nat.pow_pos hp.pos)
  have rel : (1:ℤ)*(↑L:ℤ)^2 ≡ (↑(c^2):ℤ) [ZMOD ↑(p^k)] := by
    rw [one_mul,←Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr (near_mod neighbor)
  obtain ⟨s,lo,_,bound,joint⟩ := match_strict_short lt same div hp ep center
    (by decide : 0<1) one (A:=c^2) (a:=(↑(c^2):ℤ)) (by omega) le_rfl rel small (le_of_not_gt enough)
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

theorem match_strict_near_bounded {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k)
    (size : t<2^55) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    c^2*F≤51 → x+1<2^217*(c^2*F)^3 := by
  intro E F small
  rcases match_strict_near lt same div hp ep cp center neighbor small with h|h
  · exact h
  have es : 0<E := tenExcess_pos (by omega)
  have fp : 0<F := Nat.pos_of_mul_pos_right
    (show 0<F*p^(E.factorization p) by
      unfold F
      rw [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization es.ne').mpr le_rfl)]
      exact es)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  apply h.trans_le
  calc
    _ ≤ 2^158*(2^55*c^2)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ size) _)
    _ = 2^433*c^10 := by ring
    _ ≤ 2^434*(c^2*F)^6 := Nat.mul_le_mul (by decide)
      ((Nat.pow_le_pow_right cp (by decide : 10≤2*6)).trans
        (by rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fp) _))
    _ = _ := by ring

theorem match_strict_away {x y p e L k t : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+1 ∨ L+1=t*p^k)
    (size : t<2^55) (big : 2^217≤x+1) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    (∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣x+1 ∧ 10*(x+1).factorization q < (y+1).factorization q) ∧
    (2^235≤x+1 → 52≤F) := by
  intro E F
  have lim : F≤51 → x+1<2^217*F^3 := by
    simpa only [one_pow,one_mul] using
      match_strict_near_bounded lt same div hp ep (by decide : 0<1) center neighbor size
  constructor
  · apply SinglePrime.other same hp
    change F≠1
    intro h
    rw [h,one_pow,mul_one] at lim
    exact (lim (by decide)).not_ge big
  intro height
  by_contra! tiny
  have f : F≤51 := by omega
  have z := (lim f).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f 3))
  omega

#print axioms match_strict_away
#print axioms match_strict_near
#print axioms match_strict_near_bounded
end ErdosWoods.Three
