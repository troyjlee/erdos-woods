import OrdersLadder

/-!
# Log costs at the completion step and at each full stage
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}


namespace Ladder
variable (A : Ladder K D M P r δ)


def price (i : Fin (k+1)) := M.room (P i) A.base (A.active i)

theorem simple (i : Fin (k+1)) :
    A.price i = M.high + M.payment (P i) + A.length i := rfl

theorem bounds (i : Fin (k+1)) :
    A.price i ≤ r i ∧ r i ≤ A.price i + i.val*δ := by
  induction i using Fin.induction with
  | zero =>
    simp only [simple,A.length_zero,residual,Fin.val_zero,Nat.cast_zero,zero_mul]
    constructor <;> linarith
  | succ i ih =>
    rw [simple,length_succ,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rw [simple,Fin.val_castSucc] at ih
    have h := A.below i
    have h' := A.above i
    unfold residual at h h'
    constructor <;> linarith only [ih,h,h']

theorem active_last : A.active (Fin.last k) = univ := by
  ext (_|⟨j,x⟩)
  · simp
  simp [Fin.le_last]

def size := ∑ x, (A.base x).len

theorem total : M.high + A.size ≤ r (Fin.last k) := by
  have h := (A.bounds (Fin.last k)).1
  rw [simple,length,active_last] at h
  unfold size
  linarith only [h,M.payment_nonneg (P (Fin.last k))]

def extra (i : Fin (k+1)) := univ.filter (fun j : Fin k => i < j.succ)

theorem extra_last : extra (Fin.last k) = ∅ := by
  ext j; simp [extra,Fin.le_last]

theorem extra_succ (i : Fin k) : extra i.castSucc = insert i (extra i.succ) := by
  ext j
  simp only [extra,mem_filter,mem_univ,true_and,mem_insert]
  change i.val < j.val+1 ↔ j = i ∨ i.val+1 < j.val+1
  omega

theorem remaining (i : Fin (k+1)) :
    A.length i + ∑ j ∈ extra i, (∑ x, (A.R j).length x) = A.size := by
  induction i using Fin.reverseInduction with
  | last => rw [extra_last,sum_empty,add_zero,length,active_last];rfl
  | cast i ih =>
    have h : i ∉ extra i.succ := by simp [extra]
    rw [extra_succ,sum_insert h]
    rw [length_succ,add_assoc] at ih
    exact ih

def multiplier (i : Fin (k+1)) := ∏ j ∈ extra i, (A.R j).multiplier

theorem cost (i : Fin (k+1)) :
    let H := M.payment (P i) + M.high + A.size
    H ≤ r i + finrank ℚ K * log (A.multiplier i) ∧
    r i + finrank ℚ K * log (A.multiplier i) ≤ H + i.val*δ := by
  dsimp only
  have hn (j : Fin k) : 0 < ((A.R j).multiplier:ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (A.nz j))
  rw [multiplier,Nat.cast_prod,log_prod (fun j _ => (hn j).ne'),mul_sum]
  simp_rw [← Runs.price]
  have h := A.bounds i
  rw [simple] at h
  constructor <;> linarith only [h,A.remaining i]

#print axioms cost
end Ladder
end ErdosWoods.Comparison.Orders.Tree.Tiling
