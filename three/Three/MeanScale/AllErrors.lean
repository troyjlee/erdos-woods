import Three.MeanScale.RowError
import Three.MeanScale.FactorError
import Three.MeanScale.LiouvilleError
import Three.Precision.Estimates

/-! # A common error of 230 / (2^96 Q⁴ √Q) for the arithmetic queries -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.MeanScale
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
open w403962.w816080.v235887
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {a : v235887 K dep τ}
open w403962.w816080.v235887.v295377
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
variable (V : a.v295377)

private theorem budget (h : K.w919035) :
    131 * width K * K.J ≤ 230 * unitError K.Q * (K.w338779*K.J) ∧
    4 ≤ 230 * unitError K.Q * (K.w338779*K.J) := by
  have hj := h.w705503
  have cap : 131 * width K * K.J ≤ 230 * unitError K.Q * (K.w338779*K.J) := by
    rw [width]
    have hh : 131 * K.w014017 ≤ 230 * K.w338779 := by
      linarith only [h.w797536.1,h.w355061]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_pos (rate_pos h) hj).le]
  have big := one_le_mul_of_one_le_of_one_le (one h) h.w388164
  exact ⟨cap,(by linarith only [big] : 4 ≤ 131*width K*K.J).trans cap⟩

theorem estimates (fine : Accurate V) (h : K.w919035) (hneg : K.w291762) (hs : w554842 K dep τ) :
    Precision.Estimates V (230 * unitError K.Q) := by
  obtain ⟨cap,add⟩ := budget h
  have positive := mul_pos (pos h) h.w705503
  have three : 3*width K*K.J ≤ 230*unitError K.Q*(K.w338779*K.J) := by
    linarith only [positive,cap]
  have eighteen : 18*width K*K.J ≤ 230*unitError K.Q*(K.w338779*K.J) := by
    linarith only [positive,cap]
  refine ⟨add,?_,?_,?_,?_⟩
  · intro z x hz hx hw
    exact (upper V h hs z x hz hx hw).trans three
  · intro z x hz hx ht
    exact (neg_le_neg three).trans (lower V fine h hs z x hz hx ht)
  · intro z l u g b s hz hl hp hd hg small hw
    exact (factor V fine h hneg hs z l u g b s hz hl hp hd hg small hw).trans cap
  · intro z ω γ x x' hz ok hω van hx hy hw hb hc
    exact (liouville V fine h hs z ω γ x x' hz ok hω van hx hy hw hb hc).trans
      (add_le_add le_rfl eighteen)

#print axioms estimates
end ErdosWoods.Three.MeanScale
