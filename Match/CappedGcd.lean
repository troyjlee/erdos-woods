import Match.CappedExtra

/-!
# The remaining common-divisor term in the relative height bound

With Y = XV and X^h = VB, the estimate retains log gcd(V^k,B)
whenever 5(k+1) ≤ h. It applies even when the two endpoint
divisibilities are unknown.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y h k V B Z : ℕ}

namespace SquareRate

private theorem short_outer (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (small : y<3*2^72 ∨ y<4*5^7*(x+2)) :
    38134087880 * log ((y:ℝ)+1) ≤ 94542184130 * log ((x:ℝ)+1) + 1061770668200 := by
  rcases small with small|close
  · rcases lt_or_ge y (3*2^41) with low|big
    · have cut := log_centre_cut low
      norm_num only [Nat.cast_ofNat] at cut
      linarith only [cut,match_height same,log_two_lt_d9,log_three_lt_d9]
    have hx : 0<x := Nat.pos_of_ne_zero (by
      rintro rfl
      have := match_zero same
      omega)
    obtain ⟨central,all⟩ := same_radicals hx (by omega : 0<y) same
    have bound := short_bound rowTransfer.height.rows.six big
    rw [←central,←all,log_split hx] at bound
    have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
    have middle := log_rad_le (by omega : 0<x+1)
    rw [Nat.cast_succ] at middle
    have le := log_centre_cut small
    norm_num only [Nat.cast_ofNat] at le
    linarith only [bound,outer,middle,le,log_two_lt_d9,log_three_lt_d9,
      repeated_nonneg 5 (y*(y+2)),repeated_nonneg 2 (y+1)]
  have le : (y:ℝ)+1 ≤ 2^20*((x:ℝ)+1) := by
    exact_mod_cast (show y+1≤2^20*(x+1) by omega)
  have lg := log_le_log (by positivity) le
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at lg
  linarith only [lg,log_two_lt_d9,log_centre_nonneg x]

theorem full_extra (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (mid : y+1=(x+1)*V) (div : Z∣V^k)
    (cap : (y+1)*Z∣(x+1)^(h+1)) (hh : 5*(k+1)≤h) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) + 42625745960*log Z ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) + 1061770668200*h := by
  have zp : 0<Z := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos cap (by positivity))
  by_cases early : y < 3*2^72 ∨ y < 4*5^7*(x+2)
  · have l : ((y:ℝ)+1)*Z ≤ ((x:ℝ)+1)^(h+1) := by
      exact_mod_cast Nat.le_of_dvd (by positivity) cap
    have lg := log_le_log (by positivity) l
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_add,Nat.cast_one] at lg
    linarith only [lg,mul_le_mul_of_nonneg_left (short_outer same early) (Nat.cast_nonneg (α:=ℝ) h)]
  push Not at early
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨g,hg,dt,fee⟩ := savings hx same early.2
  have b := Extra.sum_first hx early.1 same mid zp div cap hh hg dt
  linarith only [b,mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α:=ℝ) h)]

theorem full_gcd (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (mid : y+1=(x+1)*V) (prod : V*B=(x+1)^h) (hh : 5*(k+1)≤h) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) + 42625745960*log ((V^k).gcd B) ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) + 1061770668200*h := by
  apply full_extra same mid (Nat.gcd_dvd_left _ B) _ hh
  rw [pow_succ',←prod,mid,←mul_assoc]
  exact Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right _ _)

#print axioms full_gcd
end SquareRate
end ErdosWoods.Three
