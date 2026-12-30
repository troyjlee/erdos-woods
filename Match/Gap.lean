import Match.Repeated
import Match.ShortMatch
import Three.BeneluxTripleParity

/-! # Improving the relative constant using genuine repeated factors -/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Real

/-- Nearly balanced row weights at the larger cut, with eleven and five excess factors. -/
def deep : Rates :=
  ⟨159, 160, 15018234927295, 13720099844600, 1163836189397, 2298025132408,
    63051744573032, 34785365002664, 11, 5, false⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem deep_valid : deep.Valid (Thousand.catalog .n50) := by decide +kernel

variable {x y : ℕ}

theorem deep_bound (analytic : SixInput Thousand.catalog) (hy : 3*2^72 ≤ y) :
    0.81 * log ((y:ℝ)+1) + 0.086437 * log (rad (y+1)) +
      0.077494 * repeated 11 (y*(y+2)) + 0.153015 * repeated 5 (y+1) ≤
      log (tripleRad y) + 19.082 := by
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) hy, hy⟩
  have e := Rates.estimate ready deep_valid (analytic _ y ready)
  norm_num [Rates.fee,Rates.marked,deep,Thousand.catalog,Thousand.shape50] at e
  linarith only [e, log_centre_nonneg y, nonneg_rad (y+1),
    repeated_nonneg 11 (y*(y+2)), repeated_nonneg 5 (y+1)]

private theorem close (hx : 0 < x) (small : y < 4*5^11*(x+2)) :
    log ((y:ℝ)+1) ≤ 3.596992 * log ((x:ℝ)+1) + 20.345 := by
  have z : y+1 ≤ 2^28 * (x+1)^2 :=
    le_trans (Nat.succ_le_of_lt small) (Nat.mul_le_mul (by decide) (by nlinarith))
  have h := log_le_log (by positivity : (0:ℝ) < (y:ℝ)+1)
    (by exact_mod_cast z : (y:ℝ)+1 ≤ 2^28 * ((x:ℝ)+1)^2)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_centre_nonneg x, log_two_lt_d9]

private theorem charged (hx : 0 < x)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (big : 4*5^11*(x+2) ≤ y) :
    0.077494 * repeated 11 (y*(y+2)) + 0.153015 * repeated 5 (y+1) +
      (2*log ((x:ℝ)+1) - log (rad (x*(x+2)))) +
      0.913563 * (log ((x:ℝ)+1) - log (rad (x+1))) ≥ 2.603 := by
  have hy : 0 < y := by omega
  have outerBound := (log_rad_le (by positivity : 0 < x*(x+2))).trans (upper_end hx)
  have middleBound := log_rad_le (by omega : 0 < x+1)
  rw [Nat.cast_succ] at middleBound
  have sound (i : ℕ) (hi : i < 3) (e : ¬8 ∣ y+i) (t : ¬3 ∣ y+i) :
      11 * log 5 ≤ repeated 11 (y+i) := by
    have h := growth 11 (by omega : 0 < x+i) (same i hi) e t (by omega)
    rwa [Nat.cast_ofNat] at h
  have endPaid (alt : (¬8 ∣ y ∧ ¬3 ∣ y) ∨ (¬8 ∣ y+2 ∧ ¬3 ∣ y+2)) :
      1.3719 ≤ 0.077494 * repeated 11 (y*(y+2)) := by
    rw [end_repeats 11 hy]
    rcases alt with ⟨a,b⟩|⟨a,b⟩
    · have l := sound 0 (by decide) a b
      rw [Nat.add_zero] at l
      linarith only [l, repeated_nonneg 11 (y+2), log_five_gt_d9]
    linarith only [sound 2 (by decide) a b, repeated_nonneg 11 y, log_five_gt_d9]
  have midPaid (a : ¬8 ∣ y+1) (b : ¬3 ∣ y+1) :
      1.2313 ≤ 0.153015 * repeated 5 (y+1) := by
    have h := growth 5 (by omega : 0 < x+1) (same 1 (by decide)) a b (by omega)
    rw [Nat.cast_ofNat] at h
    linarith only [h,log_five_gt_d9]
  have eq : x.primeFactors = y.primeFactors := same 0 (by decide)
  have parity : 2 ∣ x ↔ 2 ∣ y := by
    simpa [Nat.mem_primeFactors, Nat.prime_two, hx.ne',hy.ne'] using
      (show 2 ∈ x.primeFactors ↔ 2 ∈ y.primeFactors by rw [eq])
  by_cases even : 2 ∣ y
  · have dx : 8 ∣ x*(x+2) := by
      rcases (show 4 ∣ x ∨ 4 ∣ x+2 by omega) with h|h
      · exact Nat.mul_dvd_mul h (by omega : 2 ∣ x+2)
      · exact Nat.mul_dvd_mul (by omega : 2 ∣ x) h
    have gain := (log_rad_eight (by positivity) dx).trans (upper_end hx)
    by_cases mid : 3 ∣ y+1
    · linarith only [gain, endPaid (by omega), repeated_nonneg 5 (y+1),
        middleBound, log_two_gt_d9]
    linarith only [gain, midPaid (by omega) mid, repeated_nonneg 11 (y*(y+2)),
      middleBound, log_two_gt_d9]
  have endGain := endPaid (by omega)
  by_cases eight : 8 ∣ y+1
  · have mod8 := Benelux.odd_pair_mod_eight (by omega) (by omega) eq (same 2 (by decide))
    have gain := log_rad_eight (by omega : 0 < x+1) (by omega)
    rw [Nat.cast_succ] at gain
    linarith only [endGain,gain,outerBound,log_two_gt_d9,repeated_nonneg 5 (y+1)]
  by_cases mid : 3 ∣ y+1
  · have l := sound 0 (by decide) (by omega) (by omega)
    rw [Nat.add_zero] at l
    have r := sound 2 (by decide) (by omega) (by omega)
    rw [end_repeats 11 hy]
    linarith only [l,r,log_five_gt_d9,repeated_nonneg 5 (y+1),outerBound,middleBound]
  linarith only [endGain,midPaid eight mid,outerBound,middleBound]

theorem gap_upper (analytic : SixInput Thousand.catalog) (hx : 0 < x)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    log ((y:ℝ)+1) ≤ 3.596992 * log ((x:ℝ)+1) + 20.345 := by
  rcases lt_or_ge y (3*2^72) with h|h
  · exact short_match analytic hx h same
  rcases lt_or_ge y (4*5^11*(x+2)) with small|big
  · exact close hx small
  obtain ⟨central,all⟩ := same_radicals hx (by omega : 0 < y) same
  have upper := deep_bound analytic h
  rw [← central, ← all, log_split hx] at upper
  linarith only [upper,charged hx same big,log_centre_nonneg x]

end ErdosWoods.Three
