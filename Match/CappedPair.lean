import Match.Capped

/-!
# Two square rows with cap-dependent repetition depths

For caps ten and eleven it pays to count nine or ten excess powers
respectively, with one copy of each square row. At the two exceptional
primes the certificate pays the full local cost before counting repeats.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real

variable {x y : ℕ}

def pair_ten : Rates :=
  ⟨1, 1, 94159412621, 86017034941, 0, 8630363059, 396283766208, 227040451809, 0, 9, true⟩

def pair_eleven : Rates :=
  ⟨1, 1, 94159412621, 86017034941, 0, 7843344036, 396283766208, 227800624638, 0, 10, true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem pair_ten_valid : pair_ten.Valid (Thousand.catalog .n50) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem pair_eleven_valid : pair_eleven.Valid (Thousand.catalog .n50) := by decide +kernel

theorem match_short_capped (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^11) (small : y < 3*2^72) :
    log ((y:ℝ)+1) ≤ 3.3 * log ((x:ℝ)+1) + 21 := by
  rcases lt_or_ge y (3*2^41) with low|hi
  · have p := Nat.le_of_dvd (by positivity) cap
    have h := log_le_log (by positivity) (show (y:ℝ)+1 ≤ ((x:ℝ)+1)^11 by exact_mod_cast p)
    rw [log_pow,Nat.cast_ofNat] at h
    have l := log_centre_cut low
    norm_num only [Nat.cast_ofNat] at l
    linarith only [h,l,log_two_lt_d9,log_three_lt_d9]
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0<y) same
  have bound := short_bound rowTransfer.height.rows.six hi
  rw [←central,←all,log_split hx] at bound
  have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have middle := log_rad_le (by omega : 0<x+1)
  rw [Nat.cast_succ] at middle
  have le := log_centre_cut small
  norm_num only [Nat.cast_ofNat] at le
  linarith only [bound,outer,middle,le,log_two_lt_d9,log_three_lt_d9,
    repeated_nonneg 5 (y*(y+2)),repeated_nonneg 2 (y+1)]

theorem match_height_ten (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^10) :
    log ((y:ℝ)+1) ≤ 3.332993 * log ((x:ℝ)+1) + 21.283 := by
  rcases lt_or_ge y (3*2^72) with small|big
  · have short := match_short_capped same (cap.trans (pow_dvd_pow _ (by decide))) small
    linarith only [short,log_centre_nonneg x]
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0<y) same
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) big, big⟩
  have upper := Rates.estimate ready pair_ten_valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,pair_ten,Thousand.catalog,Thousand.shape50] at upper
  rw [←central,←all,log_split hx] at upper
  have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have middle := log_rad_le (by omega : 0<x+1)
  rw [Nat.cast_succ] at middle
  have c := capped_full_k (by omega) (by omega) (by decide : 9≤9) (same 1 (by decide)) cap
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at c
  linarith only [c,upper,outer,middle,log_centre_nonneg x]

theorem match_height_eleven (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣(x+1)^11) :
    log ((y:ℝ)+1) ≤ 3.354823 * log ((x:ℝ)+1) + 21.491 := by
  rcases lt_or_ge y (3*2^72) with small|big
  · linarith only [match_short_capped same cap small,log_centre_nonneg x]
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0<y) same
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) big, big⟩
  have upper := Rates.estimate ready pair_eleven_valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,pair_eleven,Thousand.catalog,Thousand.shape50] at upper
  rw [←central,←all,log_split hx] at upper
  have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have middle := log_rad_le (by omega : 0<x+1)
  rw [Nat.cast_succ] at middle
  have c := capped_full_k (by omega) (by omega) (by decide : 10≤10) (same 1 (by decide)) cap
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at c
  linarith only [c,upper,outer,middle,log_centre_nonneg x]

#print axioms match_height_ten
#print axioms match_height_eleven
end ErdosWoods.Three
