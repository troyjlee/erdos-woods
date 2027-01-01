import Match.ExcessShort

/-! # Excess away from a prime with a near-multiple cofactor -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1600
namespace ErdosWoods.Three
open Benelux

private theorem near_mod {L M t c : ℕ} (near : L=t*M+c ∨ L+c=t*M) :
    L^2 ≡ c^2 [MOD M] := by
  rcases near with h|h
  · apply Nat.ModEq.pow 2
    rw [h];simp [Nat.ModEq]
  apply Nat.ModEq.add_right_cancel' (L*c)
  rw [sq,sq,←mul_add,show c*c+L*c=(L+c)*c by ring,h]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left M t) L)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left M t) c)).symm

theorem match_excess_near {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    x+1<2^392*(c^2*F)^5 ∨ (x+1)^2<2^158*((t+1)*c^2)^5 := by
  intro E F
  by_cases small : x+1<2^392*(c^2*F)^5
  · exact .inl small
  right
  have pos : 0<(↑(c^2):ℤ) := by positivity
  have one : 1≤(p^e)^2 := Nat.pow_pos (Nat.pow_pos hp.pos)
  have rel : (1:ℤ)*(↑L:ℤ)^2 ≡ (↑(c^2):ℤ) [ZMOD ↑(p^k)] := by
    rw [one_mul,←Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr (near_mod neighbor)
  obtain ⟨s,lo,_,bound,joint⟩ := match_concentration_short lt same div hp ep center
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

theorem match_excess_near_bounded {x y p e L k t c : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (cp : 0<c)
    (center : x+1=p^e*L) (neighbor : L=t*p^k+c ∨ L+c=t*p^k)
    (size : t<2^125) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    x+1<2^392*(c^2*F)^5 := by
  intro E F
  rcases match_excess_near lt same div hp ep cp center neighbor with h|h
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
    _ ≤ 2^158*(2^125*c^2)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ size) _)
    _ = 2^783*c^10 := by ring
    _ ≤ 2^784*(c^2*F)^10 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left ((Nat.le_self_pow (by decide : 2≠0) c).trans
        (Nat.le_mul_of_pos_right _ fp)) _)
    _ = _ := by ring

#print axioms match_excess_near
#print axioms match_excess_near_bounded
end ErdosWoods.Three
