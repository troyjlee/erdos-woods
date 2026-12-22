import SelectedCascadeLanding

/-!
# Edge weights and successive power variables

The cumulative variable at stage j is the product of independent
edge variables up to j. On the nonzero torus the transition is a
bijection with inverse given by adjacent ratios.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice

namespace Beam.Links
variable {N : ℕ} {B : Type}

def chain [CommMonoid B] (v : Fin (N+1) → B) (j : Fin (N+1)) :=
  ∏ i ∈ Iic j, v i

theorem chain_zero [CommMonoid B] (v : Fin (N+1) → B) :
    chain v 0 = v 0 := by
  have h : Iic (0 : Fin (N+1)) = {0} := by ext i; simp
  simp [chain,h]

theorem chain_step [CommMonoid B] (v : Fin (N+1) → B) (i : Fin N) :
    chain v i.succ = chain v i.castSucc * v i.succ := by
  have h : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
    omega
  unfold chain
  rw [h,prod_insert (by simp),mul_comm]

def diff (Q : Fin (N+1) → ℝ) : Fin (N+1) → ℝ :=
  Fin.cases (Q 0) fun j => Q j.succ - Q j.castSucc

@[simp] theorem diff_succ (Q : Fin (N+1) → ℝ) (i : Fin N) :
    diff Q i.succ = Q i.succ - Q i.castSucc := by simp [diff]

@[simp] theorem diff_zero (Q : Fin (N+1) → ℝ) : diff Q 0 = Q 0 := rfl

variable [Field B] (p : PriceAt B) {b : ℝ} (Q : Fin (N+1) → ℝ)

theorem chain_value (v : Fin (N+1) → B)
    (h : ∀ i, p.av (v i) = exp (-(diff Q i / b))) (i) :
    p.av (chain v i) = exp (-(Q i / b)) := by
  induction i using Fin.induction with
  | zero => rw [chain_zero,h,diff_zero]
  | succ j ih =>
    rw [chain_step,map_mul,ih,h,diff_succ,← exp_add]
    ring_nf

def quotient (z : Fin (N+1) → B) : Fin (N+1) → B :=
  Fin.cases (z 0) fun i => z i.succ / z i.castSucc

theorem quotient_value (z : Fin (N+1) → B)
    (h : ∀ i, p.av (z i) = exp (-(Q i / b))) (i) :
    p.av (quotient z i) = exp (-(diff Q i / b)) := by
  cases i using Fin.cases with
  | zero => simpa [quotient] using h 0
  | succ j =>
    rw [quotient,Fin.cases_succ,map_div₀,h,h,← exp_sub,diff_succ]
    ring_nf

theorem chain_quotient (z : Fin (N+1) → B)
    (h : ∀ i, z i ≠ 0) (i) : chain (quotient z) i = z i := by
  induction i using Fin.induction with
  | zero => rw [chain_zero]; rfl
  | succ j ih =>
    rw [chain_step,ih,quotient,Fin.cases_succ,mul_div_cancel₀ _ (h _)]

end Beam.Links
end ErdosWoods.Comparison.Orders.Cascade
