import Three.Decoupled.Lift

/-!
# Accounting for the terminal step of the delayed ramp

Only the rows of order one incur a terminal loss. Their total charge is
controlled by the quadratic form of the query, paying only once for each
such row in the Cauchy inequality.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
open private gram_two from Three.Decoupled.Lift

variable {A : v746865} {d : v622112 A} {K : w444176 d 2} {ι : Type} [Fintype ι]
    [DecidableEq ι] {dep : ι → ℕ}

theorem lost_le_five (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5)
    (s : w036615 dep → ℝ≥0) (h : ∀ β, s β ≤ 1) : lost s ≤ 5 := by
  have h5r : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then (1 : ℝ) else 0) ≤ 5 := by
    exact_mod_cast h5
  refine le_trans (Finset.sum_le_sum fun β _ => ?_) h5r
  split <;> simp [h]

theorem lost_charge (h : ValidBase K)
    (h5 : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then 1 else 0 : ℕ) ≤ 5)
    (s t : w036615 dep → ℝ≥0) {U : ℝ} (hU : 0 ≤ U)
    (hr : w982958.w530450 K.level (G.wt dep s t) 0 ≤ U * K.w338779) :
    376 / 1000 * lost s ≤ 6 / 10 * U := by
  let w := G.wt (n:=2) dep s t
  let f := fun β => (w ((β,false),1) : ℝ)
  let g := fun β : w036615 dep => if G.w036615.v879376 β = 1 then (1:ℝ) else 0
  have he : ∑ β, g β*f β = lost s := by
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [g, f, w, G.wt, eq_comm]
    split <;> simp_all
  have hs : ∑ β, g β ^ 2 ≤ 5 := by
    have h5r : (∑ β : w036615 dep, if G.w036615.v879376 β = 1 then (1 : ℝ) else 0) ≤ 5 := by
      exact_mod_cast h5
    refine le_trans (Finset.sum_le_sum fun β _ => ?_) h5r
    unfold g
    split <;> norm_num
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g f
  rw [he] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun i _ => sq_nonneg (f i)))
  rw [w982958.w530450, gram_two, Real.sqrt_le_iff] at hr
  have hsum : 2 * ∑ β, f β ^ 2 ≤ ∑ α, (((w (α, 0):ℝ) + w (α,1))^2 + (w (α,1):ℝ)^2) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [Fintype.sum_bool]
    have hnn : 0 ≤ (w ((β,false),0):ℝ) * w ((β,false),1) := by positivity
    unfold f
    nlinarith [sq_nonneg (↑(w ((β,true),0)) + (w ((β,true),1):ℝ))]
  simp only [Pi.zero_apply,NNReal.coe_zero,sub_zero,mul_pow,h.w877700] at hr
  have hκ := h.w001460
  have hL := h.w355061
  have htail := (mul_le_mul_of_nonneg_left hsum K.level.w963999).trans hr.2
  have hd : 3749/10000*K.w014017^2 * (2 * lost s ^2) ≤ U^2 * (3751/10000*K.w014017^2) * 5 := by
    linarith only [mul_le_mul_of_nonneg_left hc' K.level.w963999,htail,
      mul_le_mul_of_nonneg_right hκ.1 (sq_nonneg (lost s)),mul_le_mul_of_nonneg_left hκ.2.2 (sq_nonneg U)]
  refine le_of_sq_le_sq ?_ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hL 2)
  linarith only [hd, mul_nonneg (sq_nonneg U) (sq_nonneg K.w014017)]

end ErdosWoods.Three.Decoupled
