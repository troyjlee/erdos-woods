import SelectedCascadeBarcode
/-! Removing the open-radius and sampling errors for the complete bank. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K X D J : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} {P : Mux K A J D N} {Δ : Finset D}
  (σ : K →+* ℂ) (g : Sheet (board P Δ) N) {r κ : ℝ} (α : ℝ)


variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {e : K →+* F}
  [IsGalois ℚ K] [Algebra.IsAlgebraic ℚ F] {S : Gauss.System e} (Z : Zoom S)

omit [IsGalois ℚ K] [Nonempty X] in
theorem summed (U : InfinitePlace K → Sheet (board P Δ) N)
    (hk : 0 < κ) (hr : 0 < r) (hd : Dedicated P Δ) :
    κ * Bank.cost U + (κ * (∑ i, P.weight i * (α - eulerMascheroniConstant/2)) -
        (𝔼 σ, toll P (pathCost P κ α σ (Bank.gauges U α r σ))) - (𝔼 σ, abroad P κ σ)) ≤
      κ * (invoice (fun σ => U (InfinitePlace.mk σ)) - slack P Δ * log r) := by
  have h := expect_le_expect (s:=univ) fun σ _ =>
    whole σ (U (InfinitePlace.mk σ)) α hk hr hd
  simp only [expect_add_distrib,expect_sub_distrib,←mul_expect,Fintype.expect_const] at h
  exact h

variable [Bose]

theorem settle (V : (K →+* ℂ) → Sheet (board P Δ) N)
    (v : FinPlace K) (hd : Dedicated P Δ) (hk : 0 < κ) :
    After Z P (armed Δ) v hk α (invoice V) := by
  obtain ⟨U,hU⟩ := cheaper V
  intro ε he
  let δ := ε / (κ * (3 + |slack P Δ|))
  have hδ : 0 < δ := by unfold δ; positivity
  have hr := exp_pos (-δ)
  have hr' := exp_lt_one_iff.mpr (by linarith : -δ < 0)

  refine ⟨_, _, ?_, Bank.issue Z U v hd hk hr hr' hδ α⟩
  have h := summed α U hk hr hd
  rw [log_exp] at h
  have hb : δ * (κ * (3 + |slack P Δ|)) = ε := by
    exact div_mul_cancel₀ _ (by positivity)
  linarith only [h,hb,mul_le_mul_of_nonneg_left hU hk.le,
    mul_le_mul_of_nonneg_left (le_abs_self (slack P Δ)) (mul_pos hk hδ).le]


variable [Profiles] [Costs] [Degree.PenaltyTheory] [UnivBose]

/-- The matrix bound on a rectangular set of channels. The only costs
of the ordinary channels are their usual scalar rates. -/
theorem matrix (hf : SensorFormula) (hs : Core S)
    (U : (K →+* ℂ) → Sheet (board P Δ) N)
    (v : FinPlace K) (V : Finset (FinPlace K)) (hc : P.Covered V)
    (hd : Dedicated P Δ) (hn : 0 < N) (hk : 0 < κ) :
    (∑ w ∈ V, w.place.weight * (P.cost (Z.coldLab v) 0 -
      Z.mean w κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      P.cost (Z.coldLab v) (P.discount κ) - P.cost (Z.coldLab v) 0 + κ * invoice U := by
  refine compare Z P (armed Δ) hf hs v V hc hk ?_
  exact budget Z P (armed Δ) hf (valid hs) v hn hk (Eventually.of_forall
    (fun α => settle α Z U v hd hk))

#print axioms matrix
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
