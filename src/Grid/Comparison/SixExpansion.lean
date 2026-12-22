module

public import Grid.Comparison.SixTaylor
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# The mark polynomials and their expansions at one

The formulas are identities in an arbitrary commutative ring. We use
them both over a local valuation ring and over the coefficient field.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset

theorem list_range_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

namespace Slot

variable {R : Type*} [CommRing R]

def evaluate (x : Slot) (f : ℕ → ℕ) (t : R) : R :=
  ∑ r ∈ range (x.i+1), (x.coeff r : R) * t ^ f r

def direct (x : Slot) (t : R) : R := x.evaluate id t
def reversed (x : Slot) (t : R) : R := x.evaluate (fun r => x.i-r) t
def residue (x : Slot) (u : R) : R := u^x.k * x.direct (u^12) - x.reversed (u^12)

theorem taylor_cast (x : Slot) (f : ℕ → ℕ) (j : ℕ) :
    (x.taylor f j : R) = ∑ r ∈ range (x.i+1), (x.coeff r : R) * (f r).choose j := by
  simp [taylor,indices,list_range_sum,binom_eq]

theorem power_expansion (u : R) {n N : ℕ} (h : n ≤ N) :
    (u+1)^n = ∑ j ∈ range (N+1), (n.choose j:R)*u^j := by
  rw [add_pow]
  simp only [one_pow,mul_one]
  calc
    _ = ∑ j ∈ range (n+1), (n.choose j:R)*u^j := by
      apply sum_congr rfl
      exact fun _ _ => mul_comm _ _
    _ = _ := by
      apply sum_subset (range_mono (by omega : n+1 ≤ N+1))
      intro j hj h'
      have lt : n < j := by rw [mem_range] at h'; omega
      rw [Nat.choose_eq_zero_of_lt lt,Nat.cast_zero,zero_mul]

theorem expand (x : Slot) (f : ℕ → ℕ) (t : R) {N : ℕ} (h : ∀ r ≤ x.i, f r ≤ N) :
    x.evaluate f t = ∑ j ∈ range (N+1), (x.taylor f j:R)*(t-1)^j := by
  unfold evaluate
  simp_rw [taylor_cast,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun r hr => ?_)
  have ht := power_expansion (t-1) (h r (Nat.le_of_lt_succ (mem_range.mp hr)))
  rw [sub_add_cancel] at ht
  rw [ht,mul_sum]
  simp only [mul_assoc]

theorem expand_direct (x : Slot) (t : R) :
    x.direct t = ∑ j ∈ range (x.i+1), (x.ordinary j:R)*(t-1)^j :=
  expand x id t (fun _ h => h)

theorem expand_reversed (x : Slot) (t : R) :
    x.reversed t = ∑ j ∈ range (x.i+1), (x.reciprocal j:R)*(t-1)^j :=
  expand x (fun r => x.i-r) t (fun _ _ => Nat.sub_le _ _)

theorem expand_residue (x : Slot) (u : R) :
    x.residue u = ∑ j ∈ range (x.a+1), ((x.high j:R)-x.low j)*(u-1)^j := by
  have ord : u^x.k * x.direct (u^12) = x.evaluate (fun r => 12*r+x.k) u := by
    unfold direct evaluate
    rw [mul_sum]
    refine sum_congr rfl (fun r _ => ?_)
    rw [pow_add,pow_mul,id_eq]
    ring
  have rev : x.reversed (u^12) = x.evaluate (fun r => 12*(x.i-r)) u := by
    simp only [reversed,evaluate,pow_mul]
  rw [residue,ord,rev]
  rw [expand _ _ u (N := x.a) (by intro r h; unfold a; omega),
    expand _ (fun r => 12*(x.i-r)) u (N := x.a) (by intro r h; unfold a; omega),
    ← sum_sub_distrib]
  simp only [high,low,sub_mul]

end Slot
end ErdosWoods.Comparison.Four.Spectral
