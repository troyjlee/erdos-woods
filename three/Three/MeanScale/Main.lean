import Three.MeanScale.MFibres
import Three.Window.Height

/-!
# Explicit three-term estimates with no comparison hypothesis

The threshold applies to the natural logarithm of the larger
centre. The finite set below the threshold is not enumerated.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2600
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.MeanScale
open Real

open ErdosWoods.Three.Window.Application (estimate)

theorem radical (N : ℕ) (hn : 2 ≤ N) (high : (9:ℝ)/16 * 2^220235 ≤ log N) :
    N^2501 < ((N^3-N).primeFactors.prod id)^2500 := by
  have h : N^3-N = Blocks.cubic N := Nat.sub_eq_of_eq_add (Blocks.cubic_eq hn).symm
  rw [h]
  exact estimate N hn high

theorem inclusion (x y : ℕ) (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    log (y+1:ℕ) < (9:ℝ)/16 * 2^220235 :=
  Threshold.one_sided estimate lt inc

theorem counterexample (x y : ℕ) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    log (y+1:ℕ) < (9:ℝ)/16 * 2^220235 ∧
      ((y+1:ℕ):ℝ) < exp ((9:ℝ)/16 * 2^220235) := by
  have h := inclusion x y lt (fun i hi => (same i hi).symm.subset)
  refine ⟨h,?_⟩
  have u := exp_lt_exp.mpr h
  rwa [exp_log (by positivity)] at u

theorem centres (M N : ℕ) (hm : 2 ≤ M) (lt : M < N)
    (inc : ∀ i < 3, (N-1+i).primeFactors ⊆ (M-1+i).primeFactors) :
    log N < (9:ℝ)/16 * 2^220235 := by
  have h := inclusion (M-1) (N-1) (by omega) inc
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h

/-- The coefficient is less than ln 2, so passing to integer powers of
two preserves the exponent. -/
private theorem natural_aux {n r : ℕ} (h : log n < (9:ℝ)/16 * 2^r) :
    n < 2^(2^r) := by
  by_contra! le
  have g := log_le_log (show (0:ℝ) < ((2^(2^r):ℕ):ℝ) by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr le)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (log 2)] at g
  have c : (9:ℝ)/16 ≤ log 2 := by linarith only [log_two_gt_d9]
  exact h.not_ge ((mul_le_mul_of_nonneg_right c (by positivity : (0:ℝ) ≤ 2^r)).trans g)

theorem natural (x y : ℕ) (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    y+1 < 2^(2^220235) :=
  natural_aux (inclusion x y lt inc)

private theorem finite_aux (s : Set (ℕ × ℕ)) (b : ℕ)
    (h : ∀ u ∈ s, u.1 < u.2 ∧ u.2+1 < b) : s.Finite := by
  apply ((Finset.range b).finite_toSet.prod (Finset.range b).finite_toSet).subset
  rintro ⟨x,y⟩ hu
  obtain ⟨a,c⟩ := h (x,y) hu
  exact ⟨Finset.mem_range.mpr (a.trans ((Nat.lt_succ_self _).trans c)),
    Finset.mem_range.mpr ((Nat.lt_succ_self _).trans c)⟩

theorem finite :
    {u : ℕ × ℕ | u.1 < u.2 ∧ ∀ i < 3, (u.2+i).primeFactors ⊆ (u.1+i).primeFactors}.Finite :=
  finite_aux _ _ fun _ h => ⟨h.1,natural _ _ h.1 h.2⟩

#print axioms radical
#print axioms inclusion
#print axioms counterexample
#print axioms centres
#print axioms natural
#print axioms finite
end ErdosWoods.Three.MeanScale
