import SelectedCascadeRevenue
/-! Cancelling the height and sector terms separately by channel. -/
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


def basic (P : Mux K A J D N) (d : D) :=
  P.weight d * (psi (ratio (P.base d)) + (P.win d).rms)

def take (P : Mux K A J D N) (σ : K →+* ℂ) (κ α : ℝ)
    (β : D → Fin (N+1) → ℝ) (d : D) :=
  P.weight d * (κ * (α - eulerMascheroniConstant/2) -
    (∑ j, prob (P.base d) j * β d j) - κ * log ‖σ (P.win d).d‖)

omit [Nonempty X] [Fintype J] [Fintype D] in
theorem basic_le (hk : 0 < κ) (d : D) (hd : d ∉ Δ) :
    κ*(P.weight d/2) + take P σ κ α
      (pathCost P κ α σ (Bank.radii g α r)) d ≤ κ * basic P d := by
  have h := ordinary_sensor (P.base d) N (P.win d).rms (log ‖σ (P.win d).d‖) hk α
  simp only [take,pathCost,hd,dite_false,Mux.beta,Mux.rad,basic]
  unfold PowerPrice.rate at h
  exact (by have hp := P.weight_pos d; linear_combination P.weight d * h)

omit [Nonempty X] [Fintype J] [Fintype D] in
theorem take_eq (hr : 0 < r) (hd : Dedicated P Δ) (d : Δ) :
    take P σ κ α (pathCost P κ α σ (Bank.radii g α r)) d =
      κ * ((∑ j, mainCost g d j) + tailCost g d - loss P d * log r) := by

  have ht : (∑ j, prob (P.base d) j *
      pathCost P κ α σ (Bank.radii g α r) d j) =
      κ * ∑ j, ratio (P.base d) ^ j.val * Bank.radii g α r (d,j) := by
    simp only [pathCost,d.property,dite_true,mul_left_comm _ κ,←mul_sum]
    rw [abel]
  have hw := revenue g α d hr
  simp only [massAt,mul_assoc,←mul_sum] at hw
  rw [take,ht,hd.one d]
  simp
  linear_combination -κ * hw

#print axioms take_eq
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
