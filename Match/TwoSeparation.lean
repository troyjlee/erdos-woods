import Match.TwoUnique

/-! # Orienting a two-prime center by either prime or prime power -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 800
noncomputable section
namespace ErdosWoods.Three
open Benelux PowerSpacing Real
open private rad_le from Three.BeneluxGap

/-- Even the base of the larger prime power must exceed twice the smaller power. -/
theorem match_two_separation {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^61≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e)
    (shape : x+1=p^e*q^m) (orient : p^e≤q^m) : 2*p^e<q := by
  by_contra! h
  have sel := forced lt same div (by omega) hp hq shape orient
  have le := selected_part hp shape sel
  have small := (Nat.pow_le_pow_left le 5).trans_lt (match_high_upper lt same div).2
  have mp : 2≤m := by
    by_contra! lo
    have a : x+1≤2*(p^e)^2 := by
      calc
        _ ≤ p^e*q := by
          rw [shape]
          exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hq.pos (show m≤1 by omega)).trans_eq
            (pow_one _))
        _ ≤ p^e*(2*p^e) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    have b : (x+1)^5<2^123*(x+1)^2 := by
      calc
        _ ≤ (2*(p^e)^2)^5 := Nat.pow_le_pow_left a _
        _ = 32*((p^e)^5)^2 := by ring
        _ < 32*(2^59*(x+1))^2 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left small (by decide)) (by decide)
        _ = _ := by ring
    apply b.not_ge
    calc
      _ ≤ (x+1)^3*(x+1)^2 := Nat.mul_le_mul_right _
        ((by decide : (2:ℕ)^123≤(2^61)^3).trans (Nat.pow_le_pow_left high _))
      _ = _ := by ring
  have one : singlePart (y+1)=1 := by
    by_contra ne
    obtain ⟨r,pr,a,b⟩ := singlePart_witness (by omega) (by omega)
      (same 1 (by decide)) (div 1 (by decide)) ne
    have d := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
    rw [shape] at d
    rcases pr.dvd_mul.mp d with u|u
    · have := (Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow u)
      subst r
      omega
    have d2 : r^2∣x+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow u) 2).trans
        (Nat.pow_dvd_pow q mp)) _
    have := (pr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp d2
    omega
  obtain ⟨s,lo,gap,sqdiv,_⟩ := high_data lt same div
  have bound : rad (x+1)≤s*2 := by
    have c : rad (x+1)≤p*q := by
      apply rad_le (Nat.mul_pos hp.pos hq.pos)
      intro r pr d
      rw [shape] at d
      exact pr.dvd_mul.mpr ((pr.dvd_mul.mp d).imp pr.dvd_of_dvd_pow pr.dvd_of_dvd_pow)
    calc
      _ ≤ p*q := c
      _ ≤ p^e*(2*p^e) := Nat.mul_le_mul (Nat.le_self_pow ep.ne' p) h
      _ = (p^e)^2*2 := by ring
      _ ≤ s*2 := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left le 2).trans
        ((Nat.le_of_dvd (by omega : 0<s-2) sqdiv).trans (Nat.sub_le _ _)))
  obtain ⟨big,wide⟩ := ConcentratedSupport.large_of_centre lt same div gap (by omega)
  have cut := ConcentratedSupport.neutral_bound lt same div gap big wide (by decide : 0<2)
    (by
      have rp : 0<rad (x+1) :=
        Finset.prod_pos fun _ m => (Nat.prime_of_mem_primeFactors m).pos
      rw [←log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) (by exact_mod_cast bound))
    (by rw [one,Nat.cast_one,log_one];exact log_nonneg (by norm_num))
  exact cut.not_ge ((by decide : (2:ℕ)^464*2^17≤(2^61)^8).trans (Nat.pow_le_pow_left high _))

#print axioms match_two_separation
end ErdosWoods.Three
