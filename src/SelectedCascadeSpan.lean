import SelectedCascadeRank
import SelectedCascadeCross
/-! Eventual geometric estimates for finite meshes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ} {T : ℝ}
  {Δ : Finset D} {W F : ℝ}


variable [Fintype D] (S : P.Schedule v κ) (W F : ℝ)

theorem large (d : D) (j : Fin (N+1)) (b : ℝ) :
    ∀ᶠ t in atTop, b ≤ (flow S W F t d).level j := by
  filter_upwards [(corePath S d).eventually_step (step_pos (P:=P) d j) (b+F)] with t h
  rw [level]
  exact le_sub_iff_add_le.mpr h

theorem entry (d : D) (t : ℝ) :
    (flow S W F t d).edge 0 = rate (P.base d) 0 * (S.h*t) + S.γ d 0 := rfl

theorem edgeLarge (d : D) (j : Fin (N+1)) (b : ℝ) :
    ∀ᶠ t in atTop, b ≤ (flow S W F t d).edge j := by
  cases j using Fin.cases with
  | zero =>
    filter_upwards [(corePath S d).eventually_step (rate_pos (P.base d) 0) (b - S.γ d 0)] with t h
    rw [entry]
    exact sub_le_iff_le_add.mp h
  | succ i =>
    filter_upwards [(corePath S d).eventually_step (P.band d i).hi_pos
      (b+S.γ d i.castSucc - S.γ d i.succ)] with t h
    rw [flowEdge]
    change _ ≤ _ * (S.h*t) at h
    linarith only [h]

theorem gap {d e : D} {i j : Fin N} (h : (P.band d i).hi < (P.band e j).hi) (b : ℝ) :
    ∀ᶠ t in atTop, (flow S W F t d).edge i.succ + b ≤ (flow S W F t e).edge j.succ := by
  filter_upwards [(corePath S d).eventually_step (sub_pos.mpr h)
      (b+S.γ d i.succ-S.γ d i.castSucc-S.γ e j.succ+S.γ e j.castSucc)] with t ht
  rw [flowEdge, flowEdge]
  change _ ≤ _ * (S.h*t) at ht
  linarith only [ht]

theorem topGap {d e : D} (h : (P.base d).lo < (P.base e).lo) (b : ℝ) :
    ∀ᶠ t in atTop, (flow S W F t d).curve.Q + (flow S W F t d).edge 0 + b ≤
      (flow S W F t e).curve.Q := by
  have he := (tendsto_id.const_mul_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop (rate (P.base d) 0 + 1))
  filter_upwards [he,(corePath S d).eventually_step one_pos (S.γ d 0 + b),
    eventually_ge_atTop 0] with t ht hu ht₀
  change _ ≤ ((P.base e).lo - (P.base d).lo)*t at ht
  rw [entry]
  change S.h*t^2 * (P.base d).lo + _ + b ≤ S.h*t^2 * (P.base e).lo
  have hz := mul_le_mul_of_nonneg_right ht (mul_nonneg S.pos.le ht₀)
  change _ ≤ 1 * (S.h*t) at hu
  linarith only [hu,hz]

theorem below (d : D) {r : ℝ} (hr : 0 < r) (h : r ≤ (P.base d).lo) :
    (flow S W F T d).curve.full r = 0 := by
  unfold Curve.full
  refine max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr ?_))
  exact mul_le_mul_of_nonneg_left h (mul_nonneg S.pos.le (sq_nonneg T))

theorem guarded (hW : 0 ≤ W) (d : D) :
    ∀ᶠ t in atTop, ∀ r, 0 < r → 0 < (flow S W F t d).curve.full r →
      (flow S W F t d).rank 0 / r ≤ (flow S W F t d).level 0 := by
  filter_upwards [large S W F d 0 (weight P W d 0 / (P.base d).lo)] with t ht
  intro r hr he
  have h : (P.base d).lo < r := lt_of_not_ge fun h =>
    (below S W F d hr h).not_gt he
  exact le_trans (div_le_div_of_nonneg_left
    (hW.trans (spare (P:=P) hW d 0).le) (P.base d).pos h.le) ht

#print axioms guarded
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
