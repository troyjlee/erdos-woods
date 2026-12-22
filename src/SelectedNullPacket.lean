import SelectedNullTwisted

/-!
# Analytic data for the two carry generators

P m is a bounded primitive before prime summation, Q its logarithmic
counterpart. Their normalized derivatives and the exact convolution
are the only properties required in the truncation argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

def Mode.drift : Mode → ℝ → ℝ
  | .principal => fun z => -(log z + eulerMascheroniConstant)
  | .twisted => fun _ => 4*phi (1/4)

structure Packet (k : Mode) (f : ℕ → ℝ) (cut : ℕ → ℕ) where
  starts : f 0 = 0
  ends : ∀ j, f (cut j) = 0
  grow : Tendsto cut atTop atTop
  bound : ∃ C : ℝ, ∀ n, |f n| ≤ C
  mean : ℝ
  moment : ∃ c, Tendsto (fun j => k.pole * (length (cut j) f - mean * log (cut j)))
    atTop (𝓝 c)
  P : ℕ → ℝ → ℝ
  Q : ℝ → ℝ
  q : ℝ → ℝ
  P_cont : ∀ m, Continuous (P m)
  P_bound : ∃ B : ℝ, ∀ m z, |P m z| ≤ B
  Q_cont : Continuous Q
  P_deriv : ∀ {n m : ℕ} {z : ℝ}, 0 < m → m*z ∈ band n →
    HasDerivAt (P m) (m * k.char m * (f n - mean)) z
  Q_deriv : ∀ {n : ℕ} {z : ℝ}, z ∈ band n → HasDerivAt Q (q z) z
  pairing : ∀ {a b : ℝ}, 0 < a → 0 < b →
    HasSum (fun m => discount m * increment (P m) a b) (increment Q a b)
  tends : ∀ {n : ℕ} {z : ℝ}, z ∈ band n →
    Tendsto (fun j => direct k (cut j) f n z - k.pole * mean * log (cut j))
      atTop (𝓝 (q z + mean*k.drift z))

def waves (s t : ℝ) (x y : ℝ → ℝ) (m : ℕ) (z : ℝ) :=
  s*primitive 1 (m*x z) - t*primitive 1 (m*y z)

def logwaves (s t : ℝ) (x y : ℝ → ℝ) (z : ℝ) :=
  s*primitive Sine.logs (x z) - t*primitive Sine.logs (y z)

variable (s t : ℝ) (x y : ℝ → ℝ)

theorem waves_cont (hx : Continuous x) (hy : Continuous y) (m : ℕ) :
    Continuous (waves s t x y m) :=
  (continuous_const.mul (one_control.cont.comp (continuous_const.mul hx))).sub
    (continuous_const.mul (one_control.cont.comp (continuous_const.mul hy)))

theorem logwaves_cont (hx : Continuous x) (hy : Continuous y) :
    Continuous (logwaves s t x y) :=
  (continuous_const.mul (log_control.cont.comp hx)).sub
    (continuous_const.mul (log_control.cont.comp hy))

theorem waves_bound : ∃ B : ℝ, ∀ m z, |waves s t x y m z| ≤ B := by
  obtain ⟨C,hC⟩ := one_control.bounded
  refine ⟨|s| *C+|t| *C,fun m z => (abs_sub _ _).trans ?_⟩
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))

theorem waves_sum (hx : Continuous x) (hy : Continuous y) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun m => discount m * increment (waves s t x y m) a b)
      (increment (logwaves s t x y) a b) := by
  have hs := ((weighted_reverse x hx ha hb).mul_left s).sub
    ((weighted_reverse y hy ha hb).mul_left t)
  unfold logwaves
  rw [increment_sub (f:=fun z => s * primitive Sine.logs (x z))
    (g:=fun z => t * primitive Sine.logs (y z)) (continuous_const.mul (log_control.cont.comp hx))
    (continuous_const.mul (log_control.cont.comp hy)) ha hb,increment_smul,increment_smul]
  refine hs.congr_fun fun m => ?_
  unfold waves
  rw [increment_sub (f:=fun z => s * primitive 1 (m*x z))
    (g:=fun z => t * primitive 1 (m*y z)) (continuous_const.mul (one_control.cont.comp (continuous_const.mul hx)))
    (continuous_const.mul (one_control.cont.comp (continuous_const.mul hy))) ha hb,
    increment_smul,increment_smul]
  ring

namespace Scalar

variable (H : ℕ) [NeZero H]

def packet : Packet .principal (carry H) (fun M => H*M) where
  starts := carry_zero _
  ends := carry_multiple H
  grow := cycles H
  bound := ⟨H,fun n => (abs_of_nonneg (carry_nonneg H n)).le.trans (carry_lt H n).le⟩
  mean := bias H
  moment := ⟨_,by simpa only [Mode.pole,one_mul] using log_length_limit H⟩
  P := waves 1 (H^2) id (fun z => z/H)
  Q := logwaves 1 (H^2) id (fun z => z/H)
  q := fun z => kummer z - H*kummer (z/H)
  P_cont := waves_cont _ _ _ _ continuous_id (by fun_prop)
  P_bound := waves_bound _ _ _ _
  Q_cont := logwaves_cont _ _ _ _ continuous_id (by fun_prop)
  P_deriv := by
    intro n m z hm hz
    have hh := NeZero.pos H
    have h₁ := (saw_deriv (band_fract_pos hz)).comp z ((hasDerivAt_id' z).const_mul (m:ℝ))
    have h₂ := (saw_deriv (band_fract_pos (band_div hz H))).comp z
      (((hasDerivAt_id' z).const_mul (m:ℝ)).div_const (H:ℝ))
    have h := (h₁.const_mul 1).sub (h₂.const_mul ((H:ℝ)^2))
    convert h using 1
    · ext u; simp only [waves,Function.comp_apply,id_eq,Pi.sub_apply];rw [mul_div_assoc]
    rw [Mode.char,carry_saw H hz]
    field_simp
    ring
  Q_deriv := by
    intro n z hz
    have hh := NeZero.pos H
    have h₂ := (kummer_deriv (band_fract_pos (band_div hz H))).comp z
      ((hasDerivAt_id' z).div_const (H:ℝ))
    have h := ((kummer_deriv (band_fract_pos hz)).const_mul 1).sub
      (h₂.const_mul ((H:ℝ)^2))
    apply h.congr_deriv
    field_simp
  pairing := waves_sum _ _ _ _ continuous_id (by fun_prop)
  tends := fun {_ _} hz => by
    simp only [Mode.pole,one_mul,Mode.drift,mul_neg,← sub_eq_add_neg]
    exact direct_limit H hz

end Scalar
end ErdosWoods.Comparison.Orders.Null
