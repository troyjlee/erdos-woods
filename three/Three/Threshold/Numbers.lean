import Three.Threshold.Limit
import Mathlib.Tactic.FieldSimp

/-!
# Constants for the three-order test

These bounds apply already at L ≥ 2^60. The comparison hypotheses in
the preprint use 2^600. The six-parameter grid here permits 2^228.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ErdosWoods.Three.Threshold
open Real
variable {L r d : ℝ} {p j n : ℕ}

def e : ℝ := 1/951000
def price : ℝ := 999999/228987501 - 2101/100*e
def gamma : ℝ := 75339933 * (100001/30100000) / 228987501 + 3*e
def allowance : ℝ := 1/(2:ℝ)^228
def power (L : ℝ) := ⌊L/228987501⌋₊

theorem allowance_pos : 0 < allowance := by unfold allowance;positivity

def density {N : ℕ} (a : Grouped.Data N) : ℝ := log a.U / (7 * log N)

theorem density_range {N : ℕ} (a : Grouped.Data N) (hn : 2 ≤ N) :
    177299/700000 ≤ density a ∧ density a ≤ 3/7 := by
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have pos := log_pos hn'
  have den : 0 < 7 * log N := by positivity
  unfold density
  constructor
  · rw [le_div_iff₀ den]
    have t : 177333 * log N ≤ 100000 * log a.U := a.lower
    linarith only [t,pos]
  rw [div_le_iff₀ den]
  linarith only [a.upper hn]

theorem e_pos : 0 < e := by unfold e;norm_num

theorem price_pos : 0 < price := by unfold price e; norm_num

theorem charge_pos (low : 177299/700000 ≤ d) :
    101/100*e < d*price-gamma-2*e := by
  have t := mul_le_mul_of_nonneg_right low price_pos.le
  unfold price gamma e at *
  linarith only [t]

theorem charge_small (up : d ≤ 3/7) : d*price < 1 := by
  have t := mul_le_mul_of_nonneg_right up price_pos.le
  unfold price e at *
  linarith only [t]

theorem charge_nonneg (low : 177299/700000 ≤ d) : 0 ≤ d*price :=
  mul_nonneg (by linarith only [low]) price_pos.le

theorem room : 4*allowance < 101/100*e := by
  have u : (2:ℝ)^60 ≤ 2^228 := by
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    decide
  have v := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^60) u
  unfold allowance e
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 4)) (by norm_num)

theorem scale_ok (h : (2:ℝ)^228 ≤ L) : 1152921504606846976 ≤ L := by
  apply le_trans _ h
  calc
    _ = (2:ℝ)^60 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 228)

theorem power_le (big : 1152921504606846976 ≤ L) : (power L:ℝ) ≤ L/228987501 :=
  Nat.floor_le (by linarith only [big])

theorem available (big : 1152921504606846976 ≤ L) :
    (16*e)*L + (0*e)*L + (price+5*e)*L < 999999 * (power L:ℝ) := by
  have t := Nat.lt_floor_add_one (L/228987501)
  unfold power price e
  linarith only [t,big]

theorem degree_room (big : 1152921504606846976 ≤ L) :
    228986778 * (power L:ℝ) + (3*e)*L < L := by
  unfold e
  linarith only [power_le big,big]

theorem ordinary (big : 1152921504606846976 ≤ L) (pp : 0 < p)
    (tiny : (n:ℝ) < (3*e)*L*p) :
    ((power L * (228986778*p) + n : ℕ):ℝ) < L*p := by
  have u := mul_lt_mul_of_pos_right (degree_room big) (by exact_mod_cast pp : (0:ℝ) < p)
  push_cast
  linarith only [tiny,u]

theorem weighted (big : 1152921504606846976 ≤ L)
    (tiny : (n:ℝ) < (3*e)*L*p) :
    ((power L * (75339933*p*100001) + n*30100000 : ℕ):ℝ) < gamma*L*p*30100000 := by
  have u := mul_le_mul_of_nonneg_right (power_le big) (Nat.cast_nonneg (α:=ℝ) p)
  unfold gamma
  push_cast
  linarith only [u,tiny]

theorem order_room (big : 1152921504606846976 ≤ L) (pp : 0 < p) :
    ⌊(16*e)*L*p⌋₊ + ⌊(0*e)*L*p⌋₊ + ⌊(price+5*e)*L*p⌋₊ < power L * (999999*p) := by
  have lp : 0 < L := by linarith only [big]
  have ep := e_pos
  have pr := price_pos
  have a := Nat.floor_le (by positivity : (0:ℝ) ≤ (16*e)*L*p)
  have b := Nat.floor_le (by positivity : (0:ℝ) ≤ (0*e)*L*p)
  have c := Nat.floor_le (by positivity : (0:ℝ) ≤ (price+5*e)*L*p)
  have u := mul_lt_mul_of_pos_right (available big) (by exact_mod_cast pp : (0:ℝ) < p)
  apply (Nat.cast_lt (α:=ℝ)).mp
  push_cast
  linarith only [a,b,c,u]

#print axioms charge_pos
#print axioms weighted
#print axioms order_room
end ErdosWoods.Three.Threshold
