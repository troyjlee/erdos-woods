import P.M51623

/-!
# A power bound for positive primitive triples

This uses the original Project 11 theorem `w439130.w319647`. For
`a + b = c` it bounds the log defect by
`12 * log c / (log₂ (log₂ (log₂ c)) - 78)`.
When the triple logarithm is at least 152 this is at most
`12 * log c / 74`, which equals `6 * log c / 37`.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
open Real

/-- A common threshold for both applications of the radical estimate. -/
def thresholdAt (n : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ n : ℕ) : ℕ)

private theorem logb_two_pow (n : ℕ) :
    Real.logb 2 (↑((2:ℕ) ^ n) : ℝ) = n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  have h : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [h, mul_one]

private theorem third_log {n c : ℕ}
    (large : 2 ^ (2 ^ (2 ^ n : ℕ) : ℕ) ≤ c) :
    (n:ℝ) ≤ logb 2 (logb 2 (logb 2 c)) := by
  have htwo : (1:ℝ) < 2 := by norm_num
  have first := logb_le_logb_of_le htwo (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr large)
  rw [logb_two_pow] at first
  have second := logb_le_logb_of_le htwo (by positivity) first
  rw [logb_two_pow] at second
  have third := logb_le_logb_of_le htwo (by positivity) second
  rwa [logb_two_pow] at third

private theorem floor_aux (n : ℕ) : 4 ≤ 2 ^ (2 ^ (2 ^ n : ℕ) : ℕ) := by
  have grow (n : ℕ) : 2 ≤ 2 ^ (2 ^ n : ℕ) :=
    Nat.le_self_pow (by positivity) _
  exact Nat.pow_le_pow_right (i:=2) (by decide : (0:ℕ) < 2) (grow n)

private theorem threshold_at_four (n : ℕ) : 4 ≤ thresholdAt n := floor_aux n

private theorem strong_aux {a b c n : ℕ} (hn : 152 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (eq : a + b = c) (cop : a.Coprime b) (large : thresholdAt n ≤ c) :
    c ^ 31 ≤ ((a * b * c).primeFactors.prod id) ^ 37 := by
  have hc := (threshold_at_four n).trans large
  have hlog : 152 ≤ logb 2 (logb 2 (logb 2 c)) :=
    (show (152:ℝ) ≤ n by exact_mod_cast hn).trans (third_log (n:=n) large)
  have hp : 0 < log (c:ℝ) := log_pos (by exact_mod_cast (show 1 < c by omega))
  have h := w439130.w319647 a b c ha hb cop eq hc (by linarith only [hlog])
  let r := (a * b * c).primeFactors.prod id
  change log (c:ℝ) - log (r:ℝ) ≤ _ at h
  have e := h.trans (div_le_div_of_nonneg_left
    (by positivity) (by norm_num : (0:ℝ) < 74) (by linarith only [hlog]))
  have hc' : 0 < c := by omega
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (by positivity)
  change c ^ 31 ≤ r ^ 37
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow]
  push_cast
  linarith only [e]

/-- At triple logarithm 152 the log defect is at most
12/74 = 6/37 of the log of the sum. The endpoint is included. -/
theorem abc_bound_strong {n : ℕ} (hn : 152 ≤ n) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (eq : a + b = c) (cop : a.Coprime b) (large : 2^(2^(2^n : ℕ) : ℕ) ≤ c) :
    c ^ 31 ≤ ((a * b * c).primeFactors.prod id) ^ 37 :=
  strong_aux hn ha hb eq cop large

#print axioms abc_bound_strong

/-- The exponent loss can be made arbitrarily small by increasing the
triple logarithm threshold. This will bound the order of an upper form. -/
theorem abc_power {q a b c : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (eq : a + b = c) (cop : a.Coprime b) (large : thresholdAt (78+12*q) ≤ c) :
    c ^ (q-1) ≤ ((a*b*c).primeFactors.prod id) ^ q := by
  have hc := (threshold_at_four _).trans large
  have hlog := third_log (n:=78+12*q) large
  push_cast at hlog
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < log (c:ℝ) := log_pos (by exact_mod_cast (show 1 < c by omega))
  have h := w439130.w319647 a b c ha hb cop eq hc (by linarith only [hlog,q2])
  let r := (a*b*c).primeFactors.prod id
  change log (c:ℝ) - log (r:ℝ) ≤ _ at h
  have d : (0:ℝ) < 12*q := by linarith only [q2]
  have e := (le_div_iff₀ d).mp (h.trans
    (div_le_div_of_nonneg_left (by positivity) d (by linarith only [hlog])))
  have hc' : 0 < c := by omega
  have hr : 0 < r := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (by positivity)
  change c ^ (q-1) ≤ r ^ q
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  linarith only [e]

#print axioms abc_power
end ErdosWoods.Three.Benelux
