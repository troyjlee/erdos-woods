import Three.Refine.Factor
import Three.Slopes.Estimates

/-!
# Normalized comparison with a shorter factor window

After shortening the interval the Liouville term sets the scale.
The coefficient 19.3 suffices since 0.57 × 19.3 exceeds 11.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Refine
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
open w403962 w403962.w816080 w403962.w816080.v235887 w403962.w816080.v235887.v295377

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)


private theorem budget (h : K.w919035) {ε : ℝ} (enough : (193/10)/(K.Q:ℝ)^4 ≤ ε) :
    11 * K.w717789 4 * K.J ≤ ε*(K.w338779*K.J) ∧ 4 ≤ ε*(K.w338779*K.J) := by
  have hj := h.w705503
  have hq := h.w108856 4
  have hσ := mul_pos h.w604020 hj
  have cap : 11 * K.w717789 4 * K.J ≤ ε*(K.w338779*K.J) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right enough hσ.le)
    rw [w444176.w057680, mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hq.le
    linarith only [mul_le_mul_of_nonneg_right h.w797536.1 hj.le, mul_pos h.w355061 hj]
  have big : 1 ≤ K.w717789 4 * K.J :=
    one_le_mul_of_one_le_of_one_le (h.w823120 (by decide)) h.w388164
  exact ⟨cap,(by linarith only [big] : 4 ≤ 11*K.w717789 4*K.J).trans cap⟩

theorem estimates_of_error (h : K.w919035) (hneg : K.w291762) (hs : w554842 K dep τ)
    {ε : ℝ} (enough : (193/10)/(K.Q:ℝ)^4 ≤ ε) :
    Precision.Estimates V ε := by
  obtain ⟨cap,add⟩ := budget h enough
  have pos := mul_pos (h.w978070 4) h.w705503
  have three : 3*K.w717789 4*K.J ≤ ε*(K.w338779*K.J) := by linarith only [pos,cap]
  refine ⟨add,?_,?_,?_,?_⟩
  · intro z x hz hx hw
    exact (Slopes.upper V h hs z x hz hx hw).trans three
  · intro z x hz hx ht
    exact (neg_le_neg three).trans (Slopes.lower V h hs z x hz hx ht)
  · intro z l u g b s hz hl hp hd hg small hw
    exact (factor V h hneg hs z l u g b s hz hl hp hd hg small hw).trans
      (mul_le_mul_of_nonneg_right enough (mul_pos h.w604020 h.w705503).le)
  · intro z ω γ x x' hz ok hω van hx hy hw hb hc
    exact (Slopes.liouville V h hs z ω γ x x' hz ok hω van hx hy hw hb hc).trans
      (add_le_add le_rfl cap)

theorem estimates (h : K.w919035) (hneg : K.w291762) (hs : w554842 K dep τ) :
    Precision.Estimates V ((193/10)/(K.Q:ℝ)^4) :=
  estimates_of_error V h hneg hs le_rfl

end ErdosWoods.Three.Refine
