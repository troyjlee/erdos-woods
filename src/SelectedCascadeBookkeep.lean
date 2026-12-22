import SelectedCascadeRebate
/-! Finishing the real cost calculation of a complete active sheet. -/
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


def principal :=
  g.toGauge.moment (Bank.clean P Δ σ) +
    ∑ d : Δ, ((∑ j, mainCost g d j) + tailCost g d)

def slack (P : Mux K A J D N) (Δ : Finset D) :=
  ∑ d : Δ, loss P d

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] in
theorem total_take (β : D → Fin (N+1) → ℝ) :
    ∑ d, take P σ κ α β d =
      κ * (∑ i, P.weight i * (α - eulerMascheroniConstant/2)) -
        toll P β - abroad P κ σ := by
  simp only [take,toll,abroad,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_congr rfl (fun i _ => mul_left_comm (P.weight i) κ α),
    sum_congr rfl (fun i _ => mul_left_comm (P.weight i) κ (eulerMascheroniConstant / 2))]

omit [Nonempty X] in
theorem whole (hk : 0 < κ) (hr : 0 < r) (hd : Dedicated P Δ) :
    κ * (g.toGauge.moment (Bank.clean P Δ σ) + ∑ d ∈ Δᶜ, P.weight d/2) +
      (κ * (∑ i, P.weight i * (α - eulerMascheroniConstant/2)) -
        toll P (pathCost P κ α σ (Bank.radii g α r)) - abroad P κ σ) ≤
      κ * (principal σ g + (∑ d ∈ Δᶜ, basic P d) - slack P Δ * log r) := by
  let f := take P σ κ α (pathCost P κ α σ (Bank.radii g α r))
  have ha : (∑ d ∈ Δ, f d) =
      κ * ((∑ d : Δ, ((∑ j, mainCost g d j) + tailCost g d)) - slack P Δ * log r) := by
    simp only [slack,sum_mul,←sum_sub_distrib,mul_sum]

    rw [←sum_coe_sort]
    exact sum_congr rfl fun d _ => take_eq σ g α hr hd d
  have hb : κ * (∑ d ∈ Δᶜ, P.weight d/2) + (∑ d ∈ Δᶜ, f d) ≤
      κ * (∑ d ∈ Δᶜ, basic P d) := by
    rw [mul_sum,←sum_add_distrib,mul_sum]
    exact sum_le_sum fun d h => basic_le σ g α hk d (mem_compl.mp h)
  rw [←total_take,←sum_add_sum_compl Δ f,ha,principal]
  linarith only [hb]

#print axioms whole
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
