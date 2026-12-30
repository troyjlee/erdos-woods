import Match.CappedSum

/-!
# Uniform saving at the endpoint product

If the smaller endpoints are even and neither is divisible by eight,
the same holds for the larger pair by the support congruence. One of
those larger terms is then prime to 3 and earns at least seven excess
factors above 3 in the logarithmic estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y h : ℕ}

namespace SquareRate

private theorem gain (hx : 0<x) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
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

theorem savings (hx : 0<x) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (wide : 4*5^7*(x+2)≤y) :
    ∃ g : ℕ, g≤4 ∧ (2∣x → 2^g∣x*(x+2)) ∧
      708267687684 + (extra g:ℝ)*log 2 + 188113127154*log 3
        - 3600000000*repeated 7 (y*(y+2)) ≤ 1061770668200 := by
  by_cases four : 2∣x → 2^4∣x*(x+2)
  · refine ⟨4,by decide,four,?_⟩
    norm_num [extra]
    linarith only [log_two_lt_d9,log_three_lt_d9,repeated_nonneg 7 (y*(y+2))]
  push Not at four
  have a : ¬8∣x := fun f => four.2 (Nat.mul_dvd_mul f (by omega : 2∣x+2))
  have b : ¬8∣x+2 := fun f => four.2 (show 2*8∣x*(x+2) from Nat.mul_dvd_mul four.1 f)
  refine ⟨3,by decide,?_,?_⟩
  · intro e
    rcases (show 4∣x ∨ 4∣x+2 by omega) with f|f
    · exact Nat.mul_dvd_mul f (by omega : 2∣x+2)
    exact (show 2*4∣x*(x+2) from Nat.mul_dvd_mul e f)
  norm_num [extra]
  linarith only [log_two_lt_d9,log_three_lt_d9,log_five_gt_d9,gain hx same wide a b]

private theorem narrow (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (small : y < 3*2^72 ∨ y < 4*5^7*(x+2)) :
    log ((y:ℝ)+1) ≤ 3.31 * log ((x:ℝ)+1) + 23 := by
  rcases small with low|close
  · have cut := log_centre_cut low
    norm_num only [Nat.cast_ofNat] at cut
    linarith only [cut,match_height same,log_two_lt_d9,log_three_lt_d9]
  have le : (y:ℝ)+1 ≤ 2^20*((x:ℝ)+1) := by
    exact_mod_cast (show y+1≤2^20*(x+1) by omega)
  have lg := log_le_log (by positivity) le
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at lg
  linarith only [lg,log_two_lt_d9,log_centre_nonneg x]

theorem full (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (hh : 9≤h) (cap : y+1∣(x+1)^(h+1)) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) + 1061770668200*h := by
  by_cases early : y < 3*2^72 ∨ y < 4*5^7*(x+2)
  · have f := narrow same early
    have nn := log_centre_nonneg x
    have lh : (9:ℝ) ≤ h := by exact_mod_cast hh
    linarith only [mul_le_mul_of_nonneg_left f (show 0≤38134087880*(h:ℝ)+42625745960 by positivity),
      lh,mul_le_mul_of_nonneg_right lh nn,nn]
  push Not at early
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨g,hg,dt,fee⟩ := savings hx same early.2
  have b := sum_first hx early.1 same cap (by omega) hg dt
  linarith only [b,mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α:=ℝ) h)]

#print axioms full
end SquareRate
end ErdosWoods.Three
