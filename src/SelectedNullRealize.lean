import SelectedNullBalance

/-!
# Signed binary realization of a single side step
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open scoped ArithmeticFunction.Moebius

theorem slope_rat (T : ℕ) : RatVal (slope T) := by
  have h : RatVal (rows T (fun d => invChi oddChar d/d)) := by
    induction T with
    | zero => simpa using RatVal.zero
    | succ n ih =>
      rw [rows_succ]
      exact ih.add (((RatVal.int _).mul (show RatVal (oddChar (n+1)) by
        rw [oddChar_even]; split <;> first | exact .zero | exact .one)).div (.nat _))
  exact h.div (by simpa using RatVal.nat 4)

theorem quarter_count (b c : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (⌊x/4+quarter b c⌋₊:ℝ) = (rows ⌊x⌋₊ oddChar + faces b c * rows ⌊x⌋₊ chi) / 2 := by
  have he (n : ℕ) : ⌊x+n⌋₊ = ⌊x⌋₊ + n := Nat.floor_add_natCast hx _
  have e (n : ℕ) : (rows n oddChar) = (↑((n+3)/4:ℕ):ℝ) + ↑((n+1)/4:ℕ) := by
    rw [oddChar_rows,sub_eq_iff_eq_add];exact_mod_cast (by omega : n = (n+3)/4+(n+1)/4+n/2)
  rw [e,chi_rows,Twist.pulse_count,quarter,faces]
  split
  · rw [← add_div,Nat.floor_div_ofNat,show ⌊x+3⌋₊ = ⌊x⌋₊ + 3 by simpa using he 3]
    ring
  rw [← add_div,Nat.floor_div_ofNat,show ⌊x+1⌋₊ = ⌊x⌋₊ + 1 by simpa using he 1]
  ring

def halfStep (b : Bool) (t : ℝ) (d : ℕ) (c : Bool) (x : ℝ) :=
  (invChi oddChar d * rows (⌊t*x⌋₊/d) oddChar +
    faces b c * (invChi chi d * rows (⌊t*x⌋₊/d) chi)) / 2

theorem halfStep_tilt (b : Bool) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (qt : RatVal t)
    (d : ℕ) (hd : 0 < d) : Tilt (invChi oddChar d/d*t/4) (halfStep b t d) := by
  have H (a : Bool) := (Tilt.side a (qt.div (.nat d)) (by positivity)
    ((div_le_self ht.le (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans ht')).integer (μ d)
  have h : chi d = 1 ∨ chi d = -1 ∨ chi d = 0 := by unfold chi;split_ifs <;> tauto
  rcases h with h|h|h
  · refine (H b).congr ?_ fun c x hx => ?_
    · rw [invChi,oddChar,h];ring
    rw [quarter_count b c (by positivity : 0 ≤ t/d*x),div_mul_eq_mul_div,Nat.floor_div_natCast]
    unfold halfStep
    rw [invChi,invChi,oddChar,h];ring
  · refine (H (!b)).congr ?_ fun c x hx => ?_
    · rw [invChi,oddChar,h];ring
    have hh : faces (!b) c = -faces b c := by cases b <;> cases c <;> norm_num [faces]
    rw [quarter_count _ c (by positivity : 0 ≤ t/d*x),div_mul_eq_mul_div,Nat.floor_div_natCast,hh]
    unfold halfStep
    rw [invChi,invChi,oddChar,h];ring
  refine (Tilt.fixed Built.zero).congr ?_ fun c x hx => ?_ <;> simp [halfStep,invChi,oddChar,h]

theorem start_tilt (T : ℕ) (b : Bool) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (qt : RatVal t) :
    Tilt (slope T*t) (fun c x =>
      (window oddChar T ⌊t*x⌋₊ + faces b c * window chi T ⌊t*x⌋₊) / 2) := by
  refine (Tilt.sum T _ _ (halfStep_tilt b ht ht' qt)).congr ?_ fun c x _ => ?_
  · rw [slope,div_mul_eq_mul_div]
    simp only [rows,Finset.sum_div,Finset.sum_mul]
  simp only [window,halfStep,rows,Finset.sum_div,Finset.mul_sum,sum_add_distrib,add_div]

theorem delay_tilt {T : ℕ} (hT : 0 < T) (h : |slope T| < 1) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1) (qt : RatVal t) :
    Tilt (slope T*t) (fun _ x => delay T (t*x)) := by
  have ha : |slope T| / T * t ≤ 1 := by
    refine (mul_le_of_le_one_right (by positivity) ht').trans ?_
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hT : (1:ℝ) ≤ T)).trans h.le
  have he := (Tilt.plain (((slope_rat T).abs.div (.nat _)).mul qt) (by positivity) ha).copies T
  by_cases hh : 0 ≤ slope T
  · refine he.congr ?_ fun c x hx => ?_
    · rw [abs_of_nonneg hh];field_simp
    simp [delay,hh,rise,mul_assoc]
  refine ((Tilt.fixed Built.zero).sub he).congr ?_ fun c x hx => ?_
  · rw [abs_of_neg (lt_of_not_ge hh)];field_simp;ring
  simp [delay,hh,rise,mul_assoc]

theorem front_built {T : ℕ} (hT : 0 < T) (h : |slope T| < 1)
    (b : Bool) {L : ℝ} (hL : 1 ≤ L) (qL : RatVal L) :
    Built (fun c x => front T b c (x/L)) := by
  have ht : 0 < 1/L := by positivity
  have hh : 1/L ≤ 1 := one_div_le_one_div_of_le (by norm_num) hL |>.trans (by norm_num)
  have q := RatVal.one.div qL
  exact Tilt.built (((start_tilt T b ht hh q).sub (delay_tilt hT h ht hh q)).congr
    (sub_self _) fun c x _ => by rw [one_div,inv_mul_eq_div];rfl)

end ErdosWoods.Comparison.Orders.Null
