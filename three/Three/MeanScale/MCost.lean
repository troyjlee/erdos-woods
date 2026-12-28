import Three.MeanScale.NFrames
import Three.Balance.Separate

/-!
# Counting the total arithmetic error when Q is a square

For Q = z² the normalized width is exactly 1/(2^96 z⁹). The normalization
factor and every expression count are integers.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 2600
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.MeanScale
open w357961 w439130 w439130.E w439130.w873140 w357961.w075803
open w403962 w403962.w816080
open Threshold
open Bridge (scale)
open Arithmetic (Bounded adjusted initial)
open Charts (graph)
open Rule (capacity table start)
variable {s : Volume.Scale} {F J ε : ℝ} {m Q D : ℕ}

def tolerance (Q : ℕ) : ℝ := 230 * unitError Q

theorem square_rate (z : ℕ) : tolerance (z^2) = 230 / ((z:ℝ)^9 * 79228162514264337593543950336) := by
  rw [tolerance,unitError,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg z),← pow_mul,←mul_assoc ((z:ℝ)^(2*4)),← pow_succ]
  ring

theorem price {W V z : ℕ} (hw : 0 < W) (hz : 0 < z)
    (scale_eq : s.base.N = 1/W)
    (cost : (13*W+6)*230*capacity*V*997000^2 ≤ 996999*(z^9*79228162514264337593543950336)) :
    (V:ℝ)*Balance.error s (tolerance (z^2)) ≤ (1-e)*e := by
  have h : (13*(W:ℝ)+6)*230*capacity*V*997000^2 ≤ 996999*((z:ℝ)^9*79228162514264337593543950336) := by
    exact_mod_cast cost
  have w : 0 < (W:ℝ) := Nat.cast_pos.mpr hw
  have q : 0 < (z:ℝ) := Nat.cast_pos.mpr hz
  rw [Balance.error,square_rate,scale_eq,e]
  field_simp
  linarith only [h,pow_pos q 9]

structure Geometry (s : Volume.Scale) (F : ℝ) (m Q : ℕ) : Prop where
  base : Volume.Inputs s F m
  bounded : Bounded adjusted s.base scale
  delta : s.δ ≤ 1
  width : s.base.N ≤ 1
  enough : scale ≤ Q
  slack : 2*m ≤ Q^60
  pay : F * Balance.error s (tolerance Q) ≤ (1-e)*e

variable {A : v746865} {d : v622112 A} {K : w444176 d 2}

theorem atFrame (g : Geometry s F m K.Q) (h : Cutoff.Solution K) :
    Balance.Required (K.Q^12) K.J := by
  have big : 0 < K.Q := lt_of_lt_of_le (by decide +kernel : 0 < scale) g.enough
  have qty : capacity ≤ K.Q := le_trans (by decide +kernel : capacity ≤ scale) g.enough
  have hε : 0 ≤ 230*unitError K.Q := mul_nonneg (by norm_num) (rate_pos h.num).le
  exact Balance.transfer g.base g.bounded g.delta g.width hε h.num.w705503 g.pay
    (framesFor g.bounded g.delta h qty g.enough g.slack)

#print axioms atFrame
end ErdosWoods.Three.MeanScale
