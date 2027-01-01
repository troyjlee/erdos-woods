import Match.SharedExcess

/-! # A uniform dichotomy for large centers -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three
open Benelux

theorem SharedExcess.common {E P : ℕ} (ep : 2<E) (pp : 0<P)
    (support : E.primeFactors ⊆ P.primeFactors) (two : 2∣P → 8∣P) :
    3≤E.gcd P := by
  by_contra! small
  have force (p : ℕ) (pr : p.Prime) (d : p∣E) : p=2 := by
    have a := Nat.dvd_of_mem_primeFactors (support (pr.mem_primeFactors d (by omega)))
    have b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right E pp) (Nat.dvd_gcd d a)
    have c := pr.two_le
    omega
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd (show E≠1 by omega)
  have h : 2∣E := (force p pr d) ▸ d
  have pa := two (Nat.dvd_of_mem_primeFactors
    (support (Nat.prime_two.mem_primeFactors h (by omega))))
  obtain ⟨q,qr,f⟩ := Nat.exists_prime_and_dvd (show E/2≠1 by omega)
  rw [force q qr (f.trans (Nat.div_dvd_of_dvd h))] at f
  have eq : 4∣E := by
    have u := Nat.mul_dvd_mul_left 2 f
    rwa [Nat.mul_div_cancel' h] at u
  have z := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right E pp)
    (Nat.dvd_gcd eq ((show 4∣8 by decide).trans pa))
  omega

theorem match_excess_dichotomy {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^49≤x+1) :
    let E := tenExcess (x+1) (y+1)
    3*s≤128*E ∨ (x+1)^2≤E*s^3 := by
  intro E
  let P := highPart (x+1) (y+1)
  have ep : 2<E := by
    by_contra! bad
    rcases (match_high_mass lt same div).2 with a|⟨b,_⟩
    · have u : x+1<2^47*2^2 := a.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _))
      omega
    have u := (Nat.pow_le_pow_left high 5).trans_lt
      (b.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)))
    exact (by decide : ¬(2^49:ℕ)^5<2^70*2^16) u
  have h := match_high_split lt same div
  have g : 3≤E.gcd P := SharedExcess.common ep (highPart_pos _ _) h.2.2.2.2.1 h.2.1
  rcases match_excess_split lt same div gap (Nat.gcd_dvd_left E P) (Nat.gcd_dvd_right E P)
    with a|b
  · left
    rw [mul_comm]
    exact (Nat.mul_le_mul_left s g).trans a
  right
  apply le_of_mul_le_mul_right _ (show 0<3 by decide)
  exact ((Nat.mul_le_mul_left _ g).trans b).trans_eq (by unfold E;ring)

#print axioms match_excess_dichotomy
end ErdosWoods.Three
