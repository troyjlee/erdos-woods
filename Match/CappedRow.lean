import Match.Capped

/-!
# The positive square row under a central cap

Use only the positive square row, with all five central repetitions
including those for 2 and 3. Each of the first five repetitions saves
two twelfths. Their total saving is exactly the full central rate.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real

def positive_square : Rates :=
  ⟨1, 0, 47271092065, 42625745960, 0, 8525149192, 353658020248, 188113127154, 0, 5, true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem positive_square_valid : positive_square.Valid (Thousand.catalog .n50) := by
  decide +kernel

variable {x y h : ℕ}

theorem positive_square_bound (hy : 3*2^72 ≤ y) :
    38134087880 * log ((y:ℝ)+1) + 4645346105 * log (rad (y+1)) +
      8525149192 * allRepeated 5 (y+1) ≤
      47271092065 * log (tripleRad y) + 1160068140563 := by
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) hy, hy⟩
  have e := Rates.estimate ready positive_square_valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,positive_square,Thousand.catalog,Thousand.shape50] at e
  linarith only [e]

private theorem square_small (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (small : y < 3*2^72) (hh : 5≤h) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) + 1160068140563*h := by
  have u := match_height same
  have l := log_centre_cut small
  norm_num only [Nat.cast_ofNat] at l
  have inc : 38134087880 * log ((y:ℝ)+1) ≤
      137167930090 * log ((x:ℝ)+1) + 1160068140563 := by
    linarith only [u,l,log_two_lt_d9,log_three_lt_d9]
  have h5 : 0 ≤ (h:ℝ)-5 := sub_nonneg.mpr (by exact_mod_cast hh)
  linarith only [mul_le_mul_of_nonneg_left inc h5,u,l,log_two_lt_d9,log_three_lt_d9]

theorem match_square_capped (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (hh : 5≤h) (cap : y+1∣(x+1)^(h+1)) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) + 1160068140563*h := by
  rcases lt_or_ge y (3*2^72) with small|big
  · exact square_small same small hh
  have hx : 0<x := Nat.pos_of_ne_zero (by
    rintro rfl
    have := match_zero same
    omega)
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0<y) same
  have upper := positive_square_bound big
  rw [←central,←all,log_split hx] at upper
  have outer := (log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx)
  have c := capped_full (by omega) (by omega) hh (same 1 (by decide)) cap
  rw [Nat.cast_succ,Nat.cast_succ] at c
  have nn := Nat.cast_nonneg (α:=ℝ) h
  linarith only [c,mul_le_mul_of_nonneg_left upper nn,mul_le_mul_of_nonneg_left outer nn]

#print axioms match_square_capped
end ErdosWoods.Three
