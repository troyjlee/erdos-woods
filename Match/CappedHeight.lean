import Match.Capped

/-!
# Relative height bounds under a central power cap

The logarithmic inequality here works for every integral h ≥ 9 under
the cap Y ∣ X^(h+1). Neither order of the two starts nor any forward
divisibility assumption is needed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y h : ℕ}

private theorem small_height (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (small : y < 3*2^72) (hh : 9≤h) :
    (0.81*h+0.765075) * log ((y:ℝ)+1) ≤
      (2.913563*h+0.765075) * log ((x:ℝ)+1) + 20.453*h := by
  have u := match_height same
  have l := log_centre_cut small
  norm_num only [Nat.cast_ofNat] at l
  have inc : 0.81 * log ((y:ℝ)+1) ≤ 2.913563 * log ((x:ℝ)+1) + 20.453 := by
    linarith only [u,l,log_two_lt_d9,log_three_lt_d9]
  have h9 : 0 ≤ (h:ℝ)-9 := sub_nonneg.mpr (by exact_mod_cast hh)
  linarith only [mul_le_mul_of_nonneg_left inc h9,u,l,log_two_lt_d9,log_three_lt_d9]

theorem match_height_capped
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (hh : 9≤h) (cap : y+1∣(x+1)^(h+1)) :
    (0.81*h+0.765075) * log ((y:ℝ)+1) ≤
      (2.913563*h+0.765075) * log ((x:ℝ)+1) + 20.453*h := by
  rcases lt_or_ge y (3*2^72) with small|big
  · exact small_height same small hh
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0 < y) same
  have upper := deep_bound rowTransfer.height.rows.six big
  rw [←central,←all,log_split hx] at upper
  have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have middle := log_rad_le (by omega : 0 < x+1)
  rw [Nat.cast_succ] at middle
  have c := capped_logs (by omega) (by omega) (by omega : 5≤h) (same 1 (by decide)) cap
  rw [Nat.cast_succ,Nat.cast_succ] at c
  have d : 0.81 * log ((y:ℝ)+1) + 0.765075 * (log 2 + log 3) ≤
      2.913563 * log ((x:ℝ)+1) + 20.453 -
      0.153015 * (repeated 5 (y+1) + 5*(log ((x:ℝ)+1) - log (rad (x+1)))) := by
    linarith only [upper,outer,middle,repeated_nonneg 11 (y*(y+2)),
      log_two_lt_d9,log_three_lt_d9]
  linarith only [c,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) h)]

theorem match_height_fourteen
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^14) :
    log ((y:ℝ)+1) ≤ 3.421084 * log ((x:ℝ)+1) + 23.541 := by
  have d := match_height_capped same (by decide : 9≤13) cap
  norm_num only [Nat.cast_ofNat] at d
  linarith only [d,log_centre_nonneg x]

theorem match_power_fourteen
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^14) :
    (y+1)^7 < 2^238 * (x+1)^24 := by
  apply power_of_logs
  norm_num only [Nat.cast_ofNat]
  linarith only [match_height_fourteen same cap, log_two_gt_d9, log_centre_nonneg x]

#print axioms match_height_capped
#print axioms match_power_fourteen
end ErdosWoods.Three
