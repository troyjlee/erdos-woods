import SelectedCascadeIssue
/-! Summation by parts on a truncated geometric cascade. -/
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


theorem tail_mass (B : Band) (j : Fin (N+1)) :
    (∑ i, if j ≤ i then prob B i else 0) = ratio B ^ j.val := by
  induction N with
  | zero => simp [prob]
  | succ N ih =>
    cases j using Fin.cases with
    | zero => simpa using sum_prob B (N+1)
    | succ j =>
      rw [Fin.sum_univ_succ]
      simp [prob_succ,-mul_ite,← mul_ite_zero,← Finset.mul_sum,ih,pow_succ']

theorem abel (B : Band) (f : Fin (N+1) → ℝ) :
    (∑ j, prob B j * (∑ i ∈ Iic j, f i)) = ∑ i, ratio B ^ i.val * f i := by
  simp only [← tail_mass B,sum_mul,ite_mul,zero_mul,mul_sum]
  rw [sum_comm (f:=fun i j => if i ≤ j then prob B j * f i else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

def fuel (p : ℝ) := p * (log p - eulerMascheroniConstant)/2

def vertex (p q L U : ℝ) := fuel p - fuel q - (p * log L + q * log U)

theorem fuel_sum (p L : Fin (N+1) → ℝ) (U : Fin N → ℝ) :
    (∑ j : Fin N, vertex (p j.castSucc) (p j.succ) (L j.castSucc) (U j)) +
      (fuel (p (Fin.last N)) - p (Fin.last N) * log (L (Fin.last N))) =
    fuel (p 0) - (∑ j, p j * log (L j)) - ∑ j, p j.succ * log (U j) := by
  have ht : (∑ j : Fin N, fuel (p j.castSucc)) + fuel (p (Fin.last N)) =
      fuel (p 0) + ∑ j : Fin N, fuel (p j.succ) :=
    (Fin.sum_univ_castSucc (fun i => fuel (p i))).symm.trans
      (Fin.sum_univ_succ (fun i => fuel (p i)))
  simp only [vertex,sum_sub_distrib,sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i => p i * log (L i))]
  linarith only [ht]

#print axioms abel
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
