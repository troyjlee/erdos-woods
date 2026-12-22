import SelectedCascadeLinks

/-!
# A pointwise bill for triangular cascades

The payment at a stage is bounded by the positive part of the drop
from the previous line, stopping at the global cap. Drops occur on
an initial segment, so the payments telescope, even at tied endpoints.
This argument needs no discarded neighborhoods of the boundaries.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Ledger

variable {N : ℕ}

def prior (g : ℝ) (u : Fin (N+1) → ℝ) : Fin (N+1) → ℝ :=
  Fin.cases g fun i => u i.castSucc

@[simp] theorem prior_zero (g : ℝ) (u : Fin (N+1) → ℝ) : prior g u 0 = g := rfl

@[simp] theorem prior_succ (g : ℝ) (u : Fin (N+1) → ℝ) (i : Fin N) :
    prior g u i.succ = u i.castSucc := by simp [prior]

def Falls (g : ℝ) (u : Fin (N+1) → ℝ) : Prop :=
  ∀ i : Fin N, u i.succ < u i.castSucc → u i.castSucc < prior g u i.castSucc

def pool (g c : ℝ) (u : Fin (N+1) → ℝ) (i : Fin (N+1)) :=
  if u i < prior g u i then max 0 (u i - c) else 0

variable {g c : ℝ} {u : Fin (N+1) → ℝ}

theorem funded (hc : c ≤ g) (hf : Falls g u) (i : Fin (N+1)) :
    max 0 (prior g u i - max (u i) c) + pool g c u i ≤
      prior (g-c) (pool g c u) i := by
  by_cases h : u i < prior g u i
  · have he : prior (g-c) (pool g c u) i = max 0 (prior g u i - c) := by
      cases i using Fin.cases with
      | zero => simp only [prior_zero,max_eq_right (sub_nonneg.mpr hc)]
      | succ j =>
        rw [prior_succ] at h
        simp only [prior_succ,pool,hf j h,ite_true]
    rw [he]
    simp only [pool,h,ite_true]
    grind
  rw [max_eq_left (sub_nonpos.mpr ((le_of_not_gt h).trans (le_max_left ..)))]
  simp only [pool,h,ite_false,zero_add]
  cases i using Fin.cases with
  | zero => exact sub_nonneg.mpr hc
  | succ j => rw [prior_succ];unfold pool;split <;> simp

theorem telescope (hc : c ≤ g) (hf : Falls g u) :
    ∑ i, max 0 (prior g u i - max (u i) c) ≤ g - c := by
  have h := sum_le_sum (s:=univ) (fun i _ => funded hc hf i)
  rw [sum_add_distrib,Fin.sum_univ_succ (prior _ _),Fin.sum_univ_castSucc (pool g c u)] at h
  simp only [prior_zero,prior_succ] at h
  have hn : 0 ≤ pool g c u (Fin.last N) := by unfold pool;split <;> simp
  linarith

end Ledger
end ErdosWoods.Comparison.Orders.Cascade
