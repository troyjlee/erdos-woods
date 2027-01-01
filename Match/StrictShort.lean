import Match.SharedDichotomy
import Match.RadicalShort

/-! # A smaller cutoff for forcing strict tenfold growth at another prime -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 2200
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Concentration Real Comparison.Orders

theorem match_excess_small_factor {x y s B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (bp : 0<B) (bs : B≤51) (high : 2^217*B^3≤x+1) :
    s*B<3^7*tenExcess (x+1) (y+1) := by
  let X := x+1
  let E := tenExcess X (y+1)
  have ep : 0<E := tenExcess_pos (by omega)
  have sp := (FinePair.excess_multiplier lt same div gap).1
  have big : 2^217≤x+1 := (Nat.le_mul_of_pos_right _ (Nat.pow_pos bp)).trans high
  rcases match_excess_dichotomy lt same div gap (by omega) with a|a
  · have b := Nat.mul_le_mul_left s bs
    change 3*s≤128*E at a
    change s*B<3^7*E
    omega
  have xp : 0<X := by unfold X;omega
  have h := NineExcess.cost lt same div gap (by omega)
  rw [←Nat.cast_succ] at h
  change 8104021345108*log s ≤ 2707421172194*log X +
    820410560028*log E + 160760000000000 at h
  have c := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^2)
    (show (X:ℝ)^2≤E*(s:ℝ)^3 by exact_mod_cast a)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at c
  have d := log_le_log (by positivity : (0:ℝ)<2^217*(B:ℝ)^3)
    (show 2^217*(B:ℝ)^3 ≤ X by exact_mod_cast high)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at d
  have b := log_nonneg (show (1:ℝ)≤B by exact_mod_cast bp)
  have goal : (s:ℝ)*B<3^7*(E:ℝ) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat] at c d ⊢
    linarith only [h,c,d,b,log_two_gt_d9,log_three_gt_d9]
  exact_mod_cast goal

theorem match_strict_short {x y p e L k A b : ℕ} {a : ℤ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) (ep : 0<e) (center : x+1=p^e*L)
    (bp : 0<b) (bs : b≤(p^e)^2) (left : -(A:ℤ)<a) (right : a≤A)
    (rel : (b:ℤ)*L^2 ≡ a [ZMOD ↑(p^k)]) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    A*F≤51 → 2^217*(A*F)^3≤x+1 → ∃ s : ℕ, 1155≤s ∧ 2*(y-x)=x*(x+1)*(x+2)*s ∧
      p^k<s*A ∧ (s*p^e)^5<2^158*(x+1)^3 := by
  intro E F small high
  let D := p^(E.factorization p)
  let u := (x+1).factorization p
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have es : 0<E := tenExcess_pos yp
  have ap : 0<A := by omega
  have split : E=F*D := (Nat.div_mul_cancel
    ((hp.pow_dvd_iff_le_factorization es.ne').mpr (le_refl (E.factorization p)))).symm
  have fp := Nat.pos_of_mul_pos_right (split ▸ es : 0<F*D)
  have af := Nat.mul_pos ap fp
  have big : 2^217≤x+1 := (Nat.le_mul_of_pos_right _ (Nat.pow_pos af)).trans high
  have nz : 1<D := by
    by_contra! bad
    have t : E≤51 := split.le.trans ((Nat.mul_le_mul_left _ bad).trans
      (by rw [mul_one];exact (Nat.le_mul_of_pos_left _ ap).trans small))
    have g := (Nat.pow_le_pow_left big 8).trans_lt ((match_high_mass lt same div).1.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)))
    exact (by decide +kernel : ¬(2^217:ℕ)^8<2^1080*51^13) g
  have de : 0<E.factorization p := by
    by_contra! h
    unfold D at nz
    rw [show E.factorization p=0 by omega,pow_zero] at nz
    omega
  have le : e≤u := (hp.pow_dvd_iff_le_factorization xp.ne').mp ⟨L,center⟩
  have sel : 10*u≤(y+1).factorization p := by
    unfold E at de
    rw [tenExcess_factorization xp yp] at de
    unfold u
    omega
  have pu : 3≤p^u := by
    rcases eq_or_lt_of_le hp.two_le with two|three
    · have d : 2∣highPart (x+1) (y+1) := by
        rw [two]
        exact (dvd_pow_self p (show u≠0 by omega)).trans (highPart_full hp sel)
      have eight := ((match_high_split lt same div).2.1 d).trans (highPart_dvd _ _)
      have ex : 3≤u := (hp.pow_dvd_iff_le_factorization xp.ne').mp
        (show p^3∣x+1 by rw [←two];exact eight)
      exact (by rw [←two];decide : 3≤p^3).trans (Nat.pow_le_pow_right hp.pos ex)
    exact (show 3≤p from three).trans (Nat.le_self_pow (by omega : u≠0) _)
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have cut := match_excess_small_factor lt same div gap af small high
  change s*(A*F)<3^7*E at cut
  have size : s*A < (p^u)^7*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=F)
    rw [split] at cut
    calc
      _ = s*(A*F) := by ring
      _ < 3^7*(F*D) := cut
      _ ≤ (p^u)^7*(F*D) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pu _)
      _ = _ := by ring
  obtain ⟨V,v⟩ := div 1 (by decide)
  have dvd : (p^u)^9*D∣V :=
    (Nat.mul_dvd_mul (dvd_refl _) (show D∣E from ⟨F,split.trans (mul_comm _ _)⟩)).trans
      (Excess.paid v (highPart_full hp sel))
  let d := 9*(u-e)+E.factorization p
  have pay : p^(9*e+d)∣V := by
    unfold D at dvd
    rw [←pow_mul,←pow_add] at dvd
    rwa [show 9*e+d=u*9+E.factorization p by unfold d;omega]
  refine ⟨s,lo,gap,?_,?_⟩
  · by_contra! width
    have small := cofactor_power (by omega) (Excess.form lt v (by omega) gap)
      center pay bp bs left right rel width
    apply (small.trans size).not_ge
    unfold D
    rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right hp.pos (by unfold d;omega)
  have part := Nat.le_of_dvd (highPart_pos _ _) ((Nat.pow_dvd_pow p le).trans
    (highPart_full hp sel))
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ part) _).trans_lt
    (match_multiplier_ninth lt same div gap (by omega)).1

#print axioms match_excess_small_factor
#print axioms match_strict_short
end ErdosWoods.Three
