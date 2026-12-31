import Match.FineOdd

/-! # The fifteenth-power cutoff with a forced ordinary endpoint prime -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y : ℕ}

namespace FinePair

private theorem paid (hx : 1<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : log 5≤repeated 7 (y*(y+2)) := by
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 hx lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨U,u⟩ := (div 0 (by decide) : x∣y)
  change y=x*U at u
  obtain ⟨W,w⟩ := div 2 (by decide)
  obtain ⟨p,pr,hi,d⟩ := large_quotient hx lt same u w gap
  have hy : 0<y := by omega
  have sq : p^2∣y*(y+2) := by
    rw [pow_two]
    rcases pr.dvd_mul.mp d with du|dw
    · have py : p∣y := by rw [u];exact dvd_mul_of_dvd_right du _
      have px : p∣x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
        (pr.mem_primeFactors py hy.ne'))
      exact dvd_mul_of_dvd_left (by rw [u];exact Nat.mul_dvd_mul px du) _
    have py : p∣y+2 := by rw [w];exact dvd_mul_of_dvd_right dw _
    have px : p∣x+2 := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
      (pr.mem_primeFactors py (by omega)))
    exact dvd_mul_of_dvd_right (by rw [w];exact Nat.mul_dvd_mul px dw) _
  have pos : 0<y*(y+2) := by positivity
  have v := (pr.pow_dvd_iff_le_factorization pos.ne').mp sq
  have mem := pr.mem_primeFactors ((show p∣p^2 from
    dvd_pow_self _ (by decide)).trans sq) pos.ne'
  have paid : (Rates.repeats 7 p ((y*(y+2)).factorization p):ℝ)*log p ≤
      repeated 7 (y*(y+2)) :=
    single_le_sum (f := fun q => (Rates.repeats 7 q ((y*(y+2)).factorization q):ℝ)*log q)
      (fun _ hq => mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))) mem
  have one : (1:ℝ)≤Rates.repeats 7 p ((y*(y+2)).factorization p) := by
    exact_mod_cast (show 1≤Rates.repeats 7 p ((y*(y+2)).factorization p) by
      simp only [Rates.repeats,ite_eq_left hi];omega)
  have up := log_le_log (by norm_num : (0:ℝ)<5) (show (5:ℝ)≤p by exact_mod_cast hi)
  exact up.trans ((le_mul_of_one_le_left
    (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p)) one).trans paid)

private theorem gain_seven (hx : 0<x) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (wide : 4*5^7*(x+2)≤y) (a : ¬8∣x) (b : ¬8∣x+2) :
    7*log 5 ≤ repeated 7 (y*(y+2)) := by
  have hy : 0<y := by omega
  have mod := Benelux.triple_mod_eight hx hy same
  rw [end_repeats 7 hy]
  rcases (show ¬3∣y ∨ ¬3∣y+2 by omega) with low|low
  · have e := growth 7 hx (same 0 (by decide)) (by omega) low (by omega)
    norm_num only [Nat.cast_ofNat, Nat.add_zero] at e
    linarith only [e,repeated_nonneg 7 (y+2)]
  have e := growth 7 (by omega : 0<x+2) (same 2 (by decide)) (by omega) low (by omega)
  norm_num only [Nat.cast_ofNat] at e
  linarith only [e,repeated_nonneg 7 y]

theorem fifteen_upper (hx : 1<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^15)
    (big : 3*2^72≤y) (wide : 4*5^7*(x+2)≤y) :
    (38134087880*14+42625745960)*log ((y:ℝ)+1) ≤
    (137167930090*14+42625745960)*log ((x:ℝ)+1)+1055976700000*14 := by
  by_cases four : 2∣x → 2^4∣x*(x+2)
  · have a := SquareRate.sum_first (by omega) big same cap (by decide : 5≤14)
      (by decide : 4≤4) four
    norm_num [SquareRate.extra] at a
    linarith only [a,paid hx lt same div,log_two_lt_d9,log_three_lt_d9,log_five_gt_d9]
  push Not at four
  have a : ¬8∣x := fun f => four.2 (Nat.mul_dvd_mul f (by omega : 2∣x+2))
  have b : ¬8∣x+2 := fun f => four.2 (show 2*8∣x*(x+2) from Nat.mul_dvd_mul four.1 f)
  have d : 2^3∣x*(x+2) := by
    rcases (show 4∣x ∨ 4∣x+2 by omega) with f|f
    · exact Nat.mul_dvd_mul f (by omega : 2∣x+2)
    exact (show 2*4∣x*(x+2) from Nat.mul_dvd_mul four.1 f)
  have z := SquareRate.sum_first (by omega) big same cap (by decide : 5≤14)
    (by decide : 3≤4) (fun _ => d)
  norm_num [SquareRate.extra] at z
  linarith only [z,gain_seven (by omega) same wide a b,log_two_lt_d9,log_three_lt_d9,log_five_gt_d9]

end FinePair

private theorem log_of_bounds {i j k : ℕ}
    (h : (x+1)^i < 2^k * (y+1)^j) :
    (i:ℝ)*log ((x:ℝ)+1) < k*log 2 + j*log ((y:ℝ)+1) := by
  have a : ((x:ℝ)+1)^i < 2^k*((y:ℝ)+1)^j := by exact_mod_cast h
  have b := log_lt_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at b
  exact b

private theorem near_low (small : y<4*5^7*(x+2)) :
    log ((y:ℝ)+1)≤27*log 2+log ((x:ℝ)+1) := by
  have up := log_le_log (by positivity : (0:ℝ)<y+1)
    (show (y:ℝ)+1≤2^27*(x+1) by exact_mod_cast (show y+1≤2^27*(x+1) by omega))
  rwa [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at up

private theorem ge_log {k : ℕ} (big : 2^k≤x+1) : log ((2:ℝ)^k) ≤ log ((x:ℝ)+1) := by
  exact log_le_log (by positivity) (by exact_mod_cast big)

theorem match_center_fifteen_fine (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^15) : x+1<2^4398 := by
  by_contra! big
  have b := Dividing.Fifteen.lower (by omega) lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide)) (by omega) cap
  have lo := log_of_bounds b
  have ge := ge_log big
  rw [log_pow] at ge
  norm_num only [Nat.cast_ofNat] at lo ge
  have wide : 4*5^7*(x+2)≤y := by
    by_contra! small
    have up := near_low small
    linarith only [lo,up,ge,log_two_gt_d9]
  have high := FinePair.fifteen_upper (by omega) lt same div cap (by omega) wide
  linarith only [high,lo,ge,log_two_gt_d9]

#print axioms match_center_fifteen_fine
end ErdosWoods.Three
