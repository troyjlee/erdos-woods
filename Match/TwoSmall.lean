import Match.RemainderSound
import Match.RemainderRows

/-! # No all-dividing match supported at the center by two primes below 256 -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three
open PowerRemainder

theorem match_two_base_bound {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ep : 0<e) (mp : 0<m) (shape : x+1=p^e*q^m) :
    (x+1)^8<2^464*(max p q)^17 := by
  rcases lt_or_ge (x+1) (2^58) with h|h
  · have pos : 0<max p q := hp.pos.trans_le (le_max_left _ _)
    exact (Nat.pow_lt_pow_left h (by decide : 8≠0)).trans_le
      ((by decide : ((2:ℕ)^58)^8≤2^464).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)))
  rcases le_total (p^e) (q^m) with l|l
  · exact (match_two_pure lt same div h hp hq ep shape l).2.1.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _))
  exact (match_two_pure lt same div h hq hp mp (shape.trans (mul_comm _ _)) l).2.1.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _))

private theorem tested {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (pbound : p<256) (qbound : q<256) : pair p q 1 27=true := by
  have pm := table p (List.mem_range.mpr pbound) hp
  have qm := table q (List.mem_range.mpr qbound) hq
  have r := List.all_eq_true.mp allPairs p pm
  unfold row at r
  have ok := List.all_eq_true.mp r q qm
  rw [Bool.or_eq_true,Nat.beq_eq] at ok
  exact ok.resolve_left ne

theorem match_two_large_prime {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (ep : 0<e) (mp : 0<m) (shape : x+1=p^e*q^m) :
    256≤max p q := by
  by_contra! bad
  have up := match_two_base_bound lt same div hp hq ep mp shape
  have high : x+1<2^80 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 8≠0)).mp
    exact up.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad.le _)).trans
      (by decide : (2:ℕ)^464*256^17≤(2^80)^8))
  obtain ⟨large,h⟩ := match_remainder lt same div hp hq ne ep mp shape
  rcases h with w|w
  · exact PowerRemainder.exclude (tested hp hq ne (by omega) (by omega))
      hp.two_le hq.two_le ep mp shape large high w
  exact PowerRemainder.exclude (tested hq hp ne.symm (by omega) (by omega))
    hq.two_le hp.two_le mp ep (shape.trans (mul_comm _ _)) large high w

#print axioms match_two_base_bound
#print axioms match_two_large_prime
end ErdosWoods.Three
