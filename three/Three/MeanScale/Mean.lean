import P.M93290

/-!
# The averaging width from the refined height error

The height error has scale Λ² J / (2^192 Q⁹). Its square root in the level
variable is Λ / (2^96 Q⁴ √Q), so we use this width for the averaging step.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.MeanScale
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}

def unitError (q : ℕ) : ℝ := 1 / ((q:ℝ)^4 * (Real.sqrt q * 79228162514264337593543950336))
def width (K : w444176 d n) : ℝ := K.w014017 * unitError K.Q

theorem square (K : w444176 d n) : width K * width K = K.tight 9 * K.w014017 := by
  rw [width,← sq,mul_pow,unitError,div_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    w444176.tight,K.w057680,← pow_mul,←mul_assoc ((K.Q:ℝ)^(4*2)),← pow_succ]
  ring

theorem scaled (K : w444176 d n) : width K = K.w717789 4 / (Real.sqrt K.Q * 79228162514264337593543950336) := by
  rw [width,unitError,K.w057680]; ring

variable (h : K.w919035)
include h

theorem pos : 0 < width K := by
  have := h.w955518
  rw [scaled]
  exact div_pos (h.w978070 _) (by positivity)

theorem sq_big : 79228162514264337593543950336 ≤ Real.sqrt (K.Q:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show 79228162514264337593543950336^2 ≤ K.Q from le_trans (by decide) h.savingQ)

theorem smaller : 10 * width K ≤ K.w717789 4 := by
  have z := Real.sqrt_pos.mpr h.w955518
  rw [scaled,← mul_div_assoc, div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_big h]) (h.w978070 _).le

theorem root_upper : Real.sqrt (K.Q:ℝ) * 79228162514264337593543950336 ≤ K.Q :=
  (mul_le_mul_of_nonneg_left (sq_big h) (Real.sqrt_nonneg _)).trans_eq
    ((sq (Real.sqrt (K.Q:ℝ))).symm.trans (Real.sq_sqrt h.w955518.le))

theorem larger : K.w717789 5 ≤ width K := by
  have z := Real.sqrt_pos.mpr h.w955518
  rw [scaled, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (root_upper h) (h.w978070 _).le).trans_eq
    ((mul_comm _ _).trans (h.w716782 4))

theorem one : 1 ≤ width K := (h.w823120 (by decide : 5 ≤ 60)).trans (larger h)

theorem ceiling : 2*width K ≤ (⌈2*width K⌉₊ : ℝ) ∧ (⌈2*width K⌉₊ : ℝ) ≤ 3*width K ∧
    0 < ⌈2*width K⌉₊ ∧ ⌈2*width K⌉₊ ≤ K.ρ := by
  have hp := pos h
  refine ⟨Nat.le_ceil _,?_,Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_⟩
  · linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*width K),one h]
  · exact le_trans (by linarith only [smaller h,hp] : 2*width K ≤ K.w717789 4)
      (((h.w216088 (Nat.zero_le 4)).trans_eq K.w346492).trans h.low.2.2.2)

theorem rate_pos : 0 < unitError K.Q := by
  have := h.w955518
  unfold unitError
  positivity

theorem rate_lower : 1 / (K.Q:ℝ)^5 ≤ unitError K.Q := by
  have := h.w955518
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ _ 4]
  exact mul_le_mul_of_nonneg_left (root_upper h) (by positivity)

end ErdosWoods.Three.MeanScale
