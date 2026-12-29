import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Three.BeneluxReducedSquareTest

/-!
# Strict sign of the lower bilinear expression

A two-term Hölder inequality, with strictness from the unequal
fractions a/(a+1) and b/(b+1), proves the lower expression is
negative. The proof below uses the tangent inequality for log.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Reduced

private theorem weighted {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (uv : v ≠ u)
    (half : 1/2 ≠ u) {n k : ℕ} (pos : 0 < n+k) :
    u + n*(u-v) + k*(u-1/2) < u^(n+(k+1)) * 2^k / v^n := by
  let r := v/u
  let s := (1/2)/u
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have lr := Real.log_lt_sub_one_of_pos hr (by unfold r;exact (div_eq_one_iff_eq hu.ne').not.mpr uv)
  have ls := Real.log_lt_sub_one_of_pos hs (by unfold s;exact (div_eq_one_iff_eq hu.ne').not.mpr half)
  have strict : (n:ℝ)*Real.log r + k*Real.log s < n*(r-1) + k*(s-1) := by
    by_cases hn : 0 < n
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lr (by positivity))
        (mul_le_mul_of_nonneg_left ls.le (by positivity))
    have hk : 0 < k := by omega
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left lr.le (by positivity))
      (mul_lt_mul_of_pos_left ls (by positivity))
  have log := Real.log_le_sub_one_of_pos (show 0 < (r^n*s^k)⁻¹ by positivity)
  rw [Real.log_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at log
  have t : 1 + n*(1-r) + k*(1-s) < (r^n*s^k)⁻¹ := by linarith only [log,strict]
  calc
    _ = u * (1 + n*(1-r) + k*(1-s)) := by unfold r s; field_simp
    _ < u * (r^n*s^k)⁻¹ := mul_lt_mul_of_pos_left t hu
    _ = _ := by unfold r s;rw [div_pow,div_pow,div_pow,pow_add,pow_succ];field_simp;ring

private theorem holder {a b : ℝ} (ha : 1 < a) (lt : a < b)
    {n k : ℕ} (pos : 0 < n+k) :
    (a+1)^(n+(k+1))/(b+1)^n < 2^k*(a^(n+(k+1))/b^n) + 2^k := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have f := weighted (u:=a/(a+1)) (v:=b/(b+1)) (by positivity) (by positivity)
    (by intro e;field_simp at e;linarith) (by intro e;field_simp at e;linarith) pos
  have g := weighted (u:=1/(a+1)) (v:=1/(b+1)) (by positivity) (by positivity)
    (by intro e;field_simp at e;linarith) (by intro e;field_simp at e;linarith) pos
  let m := n+(k+1)
  have step : 1 <
      (a/(a+1))^m * 2^k / (b/(b+1))^n + (1/(a+1))^m * 2^k / (1/(b+1))^n := by
    apply lt_of_eq_of_lt _ (add_lt_add f g)
    field_simp
    ring
  have eq : (a/(a+1))^m * 2^k / (b/(b+1))^n + (1/(a+1))^m * 2^k / (1/(b+1))^n =
      (2^k*(a^m/b^n)+2^k) / ((a+1)^m/(b+1)^n) := by
    simp only [div_pow,one_pow]
    field_simp
  rw [eq,one_lt_div (by positivity)] at step
  exact step

private theorem high_pos {a b : ℕ} (hb : 0 < b) : 0 < high a b :=
  Nat.pos_of_mul_pos_left (by rw [high_mul];exact hb : 0 < a.gcd b * high a b)

private theorem ratio {a b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b = (low a b:ℝ)/high a b := by
  rw [div_eq_div_iff (by positivity) (by exact_mod_cast (high_pos hb).ne')]
  have eq : a * high a b = low a b * b := by
    calc
      _ = a.gcd b * low a b * high a b := by rw [low_mul]
      _ = _ := by rw [mul_comm (a.gcd b),mul_assoc,high_mul]
  exact_mod_cast eq

theorem lower_negative {a b n k : ℕ} (ha : 1 < a) (lt : a < b)
    (pos : 0 < n+k) : lower_form a b n k < 0 := by
  let m := n+(k+1)
  let u := low (a^m) (b^n)
  let v := high (a^m) (b^n)
  let w := low ((a+1)^m) ((b+1)^n)
  let z := high ((a+1)^m) ((b+1)^n)
  have hb : 0 < b := by omega
  have vp : 0 < (v:ℝ) := by exact_mod_cast (high_pos (a:=a^m) (pow_pos hb n))
  have zp : 0 < (z:ℝ) := by exact_mod_cast (high_pos (a:=(a+1)^m) (pow_pos (Nat.succ_pos b) n))
  have e : (w:ℝ)/z < 2^k*((u:ℝ)/v) + 2^k := by
    unfold w z u v
    rw [←ratio (by positivity),←ratio (by positivity)]
    push_cast
    exact holder (by exact_mod_cast ha) (by exact_mod_cast lt) pos
  have h : (w:ℝ)*v < 2^k*u*z + 2^k*z*v := by
    field_simp at e
    linarith only [e]
  have h' : (w:ℤ)*v < 2^k*u*z + 2^k*z*v := by exact_mod_cast h
  change (w:ℤ)*v - 2^k*u*z - 2^k*z*v < 0
  omega

#print axioms lower_negative

/-- Only the size remains to be checked on the lower side. -/
theorem lower_size {a b n k : ℕ} (ha : 1 < a) (lt : a < b) (pos : 0 < n+k)
    (small : (lower_form a b n k).natAbs ≤ oddRad (b+1)^2) :
    (fresh a b).gcd (b-1) ≤ oddRad (b+1) := by
  have h := Int.natAbs_pos.mpr (lower_negative ha lt pos).ne
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_of_dvd h (lower_square (by omega) lt n k)).trans small)

#print axioms lower_size

end ErdosWoods.Three.Benelux.Reduced
