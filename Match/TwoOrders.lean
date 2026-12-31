import Match.PowerOrder

/-!
# A unique candidate partner at a two-prime center

Orient the factorization by size. The smaller prime accounts for the
entire center quotient, and its orders at the two endpoints must agree.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1500
namespace ErdosWoods.Three
open Benelux

namespace PowerSpacing

theorem selected_part {x y p e q m : ℕ} (hp : p.Prime) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p≤(y+1).factorization p) :
    p^e≤highPart (x+1) (y+1) := by
  have le := (hp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp
    (show p^e∣x+1 from ⟨q^m,shape⟩)
  exact Nat.le_of_dvd (highPart_pos _ _) ((Nat.pow_dvd_pow p le).trans (highPart_full hp sel))

theorem far {x y s p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1) (hp : p.Prime)
    (shape : x+1=p^e*q^m) (sel : 10*(x+1).factorization p≤(y+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) : 2^95*s<q^m := by
  apply Nat.lt_of_mul_lt_mul_left (a:=p^e)
  rw [←shape,mul_comm]
  exact (Nat.mul_le_mul_left _ (selected_part hp shape sel)).trans_lt
    ((match_multiplier lt same div gap).2.2 high)

theorem totient {p j n : ℕ} (jp : 0<j) (ord : ∀ d : ℕ, p^d ≡ 1 [MOD n] ↔ j∣d) :
    j∣n.totient := by
  have cp : (p^j).Coprime n := by
    unfold Nat.Coprime
    rw [((ord j).mpr (dvd_refl _)).gcd_eq,Nat.gcd_one_left]
  exact (ord _).mp (Nat.ModEq.pow_totient ((Nat.coprime_pow_left_iff jp p n).mp cp))

end PowerSpacing

open PowerSpacing

theorem match_two_orders {x y p e q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^324≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (mp : 0<m)
    (shape : x+1=p^e*q^m) (orient : p≤q) :
    m=1 ∧ ∃ s j : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      2^95*s<q ∧ y+1=(x+1)*p^j ∧
      (∀ d : ℕ, p^d ≡ 1 [MOD x] ↔ j∣d) ∧ (∀ d : ℕ, p^d ≡ 1 [MOD x+2] ↔ j∣d) ∧
      j∣Nat.gcd x.totient (x+2).totient ∧ (x+1)^2≤p^(Nat.gcd x.totient (x+2).totient) := by
  have size := (orient.trans (Nat.le_self_pow mp.ne' q)).trans
    (Nat.le_self_pow (by decide : 2≠0) _)
  have sel := Excess.selected lt same div high hp hq mp shape size
  obtain ⟨one,s,j,lo,gap,_,v⟩ := match_two_primes lt same div high hp hq ep shape sel
  have l : ∀ d : ℕ, p^d ≡ 1 [MOD x] ↔ j∣d :=
    match_power_order (k:=0) (B:=1) lt same div (by decide) (by decide) (by decide) v
      (by simp) (.inl (by simp;omega))
  have r : ∀ d : ℕ, p^d ≡ 1 [MOD x+2] ↔ j∣d :=
    match_power_order (k:=2) (B:=1) lt same div (by decide) (by decide) (by decide) v
      (by simp) (.inl (by simp;omega))
  have jp : 0<j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero,mul_one] at v
    omega
  have hit := Nat.dvd_gcd (totient jp l) (totient jp r)
  refine ⟨one,s,j,lo,gap,?_,v,l,r,hit,?_⟩
  · simpa only [one,pow_one] using far lt same div high hp shape sel gap
  have lim := Excess.square_le (by omega) (by omega) (Excess.form lt v (by omega) gap)
  exact lim.trans (Nat.pow_le_pow_right hp.pos (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (by omega))) hit))

#print axioms match_two_orders
end ErdosWoods.Three
