import Match.SmallGapSound
import Match.ShortCenterCheck
import Match.ShortCenterSound
import Match.DistanceException
import Match.RepeatedCofactorBound
import Match.Center

/-!
# The gap multiplier for a prime-power center quotient

A single prime accounts for the tenfold jump. In particular a jump at
two forces 8 to divide the smaller center, and 128 to divide s−2.
The two multiplier searches and the small-center search now apply
without a hypothesis on the form of the cofactor.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1000
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.PrimeGap
open Benelux ConcentratedSupport RepeatedCofactor

variable {x y p j s : ℕ}

theorem jump (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j) :
    p∣x+1 ∧ 10*(x+1).factorization p≤(y+1).factorization p ∧ 9≤j := by
  obtain ⟨r,hr,d,sel⟩ := match_ratio_at_least_ten lt same div
  have u := hr.factorization_pos_of_dvd (by omega : x+1≠0) d
  have h := sel
  rw [v,Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply] at h
  have hit : r∣p^j := Nat.dvd_of_factorization_pos (by omega : (p^j).factorization r≠0)
  have rp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hit)
  subst r
  rw [hp.factorization_pow,Finsupp.single_eq_same] at h
  exact ⟨d,sel,by omega⟩

theorem bounds (lt : x<y) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (v : y+1=(x+1)*p^j)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (cert : p<2900 → SmallGap.clear p=true) :
    (x+1<2^200 → 2^23≤s) ∧ (x+1<2^307 → 2^18≤s) ∧
    3*2^72≤y ∧ 5^11*(x+2)≤y := by
  obtain ⟨d,sel,jump9⟩ := jump lt same div hp v
  obtain ⟨st,lo⟩ := gap_floor lt same div gap
  have g := Excess.form lt v (by omega) gap
  have dp := (highPart_prime_iff (by omega : 0<x+1) hp).mpr (And.intro d sel)
  have sq : p^2∣s-2 := by
    obtain ⟨t,_,gt,pay,_⟩ := high_data lt same div
    have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<x*(x+1)*(x+2)) (gap.symm.trans gt)
    subst t
    exact (pow_dvd_pow_of_dvd dp 2).trans pay
  have ps := Nat.le_of_dvd (by omega : 0<s-2) sq
  have eight : p=2 → 8∣x+1 := by
    rintro rfl
    exact ((match_high_split lt same div).2.1 dp).trans (highPart_dvd _ _)
  have even : p=2 → 128∣s-2 := by
    intro h
    have ed := eight h
    subst p
    have a : 64∣(x+1)^2 := pow_dvd_pow_of_dvd ed 2
    have b : 128∣s*(x+1)^2 := Nat.mul_dvd_mul (show 2∣s by omega) a
    have c : 64∣2^j := Nat.pow_dvd_pow 2 (by omega : 6≤j)
    omega
  have eq : num p j=s*((x+1)^2-1) := by
    rw [num,Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
    omega
  have no : ¬p^j∣(x+1)^8 := by
    intro hit
    apply match_no_center_nine lt same div
    rw [v,pow_succ' _ 8]
    exact Nat.mul_dvd_mul_left _ hit
  have big : 1000^2<(x+1)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have vb : (x+1)^2≤p^j := by
    have h := Nat.mul_le_mul_right ((x+1)^2-1) (show 2≤s by omega)
    unfold num at eq
    omega
  have short (h : x+1<2^200) : 2^23≤s := by
    by_contra! low
    have hi : p<2900 := by
      by_contra! large
      have := Nat.pow_le_pow_left large 2
      omega
    have vl : 2^28≤p^j := by
      have := Nat.mul_le_mul_right ((x+1)^2-1) lo
      unfold num at eq
      omega
    have vh : p^j<2^423 := by
      have := Nat.mul_le_mul low.le (Nat.pow_le_pow_left h.le 2)
      omega
    have ne : ((x+1)^2)^2≠p^j := by
      intro e
      apply no
      rw [←e,←pow_mul]
      exact Nat.pow_dvd_pow _ (by decide)
    have step : SmallGap.step p∣s-2 := by
      unfold SmallGap.step
      split
      · exact even (by assumption)
      exact sq
    exact SmallGap.sound hp vl vh lo low (by omega) ne eq step (cert hi)
  refine ⟨short,?_,?_⟩
  · intro ceiling
    rcases lt_or_ge (x+1) (2^200) with small|large
    · exact le_trans (by decide) (short small)
    by_contra! low
    have vl : 2^400≤(x+1)^2 := (by decide : (2:ℕ)^400≤(2^200)^2).trans
      (Nat.pow_le_pow_left large _)
    have vh : p^j<2^640 := by
      have := Nat.mul_le_mul low.le (Nat.pow_le_pow_left ceiling.le 2)
      omega
    have hi : p<512 := by
      by_contra! large
      have := Nat.pow_le_pow_left large 2
      omega
    have step : stride p∣s-2 := by
      unfold stride
      split
      · exact dvd_trans (by decide : 8∣128) (even (by assumption))
      exact sq
    exact clear_sound hp (vl.trans vb) vh lo low vl eq step (checked hp hi)
  rcases lt_or_ge (x+1) (2^25) with small|large
  · have largeS := short (small.trans (by decide))
    have strong : 2^22*((x+1)^2-1)≤p^j := by
      have := Nat.mul_le_mul_right ((x+1)^2-1) largeS
      unfold num at eq
      omega
    have wide : 5^11*(x+2)≤y := by
      have hv : 2*5^11≤p^j := by omega
      have := Nat.mul_le_mul_left (x+1) hv
      omega
    refine ⟨?_,wide⟩
    by_contra! smallY
    have up : (x+1)*p^j≤3*2^72 := by omega
    have hi : p<140 := by
      by_contra! large
      have b := Nat.mul_le_mul (show 1001≤x+1 by omega)
        ((Nat.pow_le_pow_left large 9).trans (Nat.pow_le_pow_right hp.pos jump9))
      omega
    have hit : ShortCenter.step p∣x+1 := by
      unfold ShortCenter.step
      split
      · exact eight (by assumption)
      exact d
    have per : (x+1)^2-1∣2*(p^j-1) := by
      rw [←num,eq]
      exact dvd_mul_left _ _
    exact not_4304 lt same div (ShortCenter.sound hp hit (by omega) up strong per no jump9
      (ShortCenter.checked hp hi))
  exact large_of_centre lt same div gap large

#print axioms bounds
end ErdosWoods.Three.PrimeGap
