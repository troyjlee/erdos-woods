import SelectedCascadeTransmit
import OAI.NumberTheory.Beal.WindowProtocol.Page

/-!
# Removing the last penalty parameter

The archimedean correction for denominators is the finite dues by the
same product formula as OpenAI's `WindowProtocol.Balance`.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss Filter Topology Asymptotic PowerPrice Sensor

namespace Carriers
variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
  [Finite X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
  (P : Mux K A J D N) (act : D → Bool)

def abroad (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * Real.log ‖σ (P.win i).d‖)

open Weighted in
omit [Finite X] [Nonempty X] [Fintype J] in
theorem meanDues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    meanDues P V κ = 𝔼 σ, abroad P κ σ := by
  have ht : Total (P.dues κ) (𝔼 σ, abroad P κ σ) := by
    simp only [abroad,expect_sum_comm,← mul_expect]
    refine Total.sum (fun i _ => Total.mul _ (Total.mul _ ?_))
    simpa using (total_log ((P.win i).d : K)).neg
  rw [meanDues,← ht.eq, wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [Mux.dues, hc _ v hn])

variable {κ : ℝ} [Costs] [Degree.PenaltyTheory] [UnivBose]
    [Algebra.IsAlgebraic ℚ F]

def owed (v₀ : FinPlace K) (κ c α : ℝ) : ℝ :=
  P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * c
    + (𝔼 σ, abroad P κ σ)
    - κ * ∑ i, P.weight i * (α - Real.eulerMascheroniConstant/2)

def Budget (v₀ : FinPlace K) (hk : 0 < κ) (c : ℝ) : Prop :=
  ∀ᶠ α in atTop, admissible Z P act hk α (owed Z P v₀ κ c α)

theorem compare (hf : SensorFormula) (hs : Core S)
    (v₀ : FinPlace K) (V : Finset (FinPlace K)) (hc : P.Covered V)
    (hk : 0 < κ) {c : ℝ} (h : Budget Z P act v₀ hk c) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ * c := by
  have ht : Tendsto (fun α : ℝ => Real.exp (-2*α)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  let r := P.cost (Z.coldLab v₀) (P.discount κ) - P.cost (Z.coldLab v₀) 0 + κ*c
  have he : Tendsto (fun α : ℝ => r + κ * (∑ i, P.weight i) * (Real.exp (-2*α)/2))
      atTop (𝓝 r) := by
    simpa using ((ht.div_const 2).const_mul (κ * ∑ i, P.weight i)).const_add r
  refine ge_of_tendsto he ?_
  filter_upwards [h] with α ha
  have hw := net Z P act hf hs v₀ V hk ha
  rw [meanDues_eq _ hc] at hw
  have eq : ∑ i, P.weight i * lossRate α =
      (∑ i, P.weight i * (α - Real.eulerMascheroniConstant/2)) +
        (∑ i, P.weight i) * (Real.exp (-2*α)/2) := by
    simp only [lossRate,mul_add,sum_add_distrib,← sum_mul]
  rw [eq,owed] at hw
  unfold r
  linear_combination hw

#print axioms compare
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
