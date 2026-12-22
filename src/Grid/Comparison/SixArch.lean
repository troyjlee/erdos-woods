module

public import Grid.Comparison.SixNonzero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The archimedean contribution of an evaluated mark

We bound the squared norm in split coordinates before applying the
logarithm. The two endpoint coefficients give the dominant terms;
the whole coefficient sum pays for the tail of each polynomial.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset Real

def epsSixth (s : Size) : ℚ := 1/2^(s.cut/6)

theorem eps_sixth (s : Size) : epsSixth s ^ 6 = eps s := by cases s <;> decide +kernel

theorem eps_unit (s : Size) : (eps s:ℝ) ≤ 1 := by
  exact (eps_small s).trans (by norm_num)

theorem root_sq_bound {s : Size} {u : ℂ} (h : ‖u^12‖ ≤ (eps s:ℝ)) :
    ‖u‖^2 ≤ (epsSixth s:ℝ) := by
  have h6 : 0 ≤ (epsSixth s:ℝ) := by unfold epsSixth; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) h6
  rw [← pow_mul,← Rat.cast_pow,eps_sixth,← norm_pow]
  exact h

theorem root_power_bound {s : Size} {u : ℂ} {k : ℕ} (h : ‖u^12‖ ≤ (eps s:ℝ))
    (hk : 0 < k) : ‖u^k‖^2 ≤ (epsSixth s:ℝ) := by
  have h1 : ‖u‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) zero_le_one
    rw [one_pow,← norm_pow]
    exact h.trans (eps_unit s)
  refine le_trans ?_ (root_sq_bound h)
  rw [norm_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (pow_le_pow_of_le_one (norm_nonneg u) h1 hk).trans (by simp)

namespace Slot
variable {x : Slot} {s : Size}

def totalCoeff (x : Slot) : ℕ := (x.indices.map x.coeff).sum

def envelope (s : Size) (x : Slot) (r : ℕ) : ℚ :=
  x.coeff r + eps s * (x.totalCoeff:ℚ)

def archSq (s : Size) (x : Slot) : ℚ :=
  x.envelope s x.i ^ 2 + epsSixth s * x.envelope s 0 ^ 2

theorem envelope_bound (x : Slot) {t : ℂ} (ht : ‖t‖ ≤ (eps s:ℝ))
    (f : ℕ → ℕ) (k : ℕ) (hk : k ≤ x.i)
    (hf : ∀ i ≤ x.i, i ≠ k → 0 < f i) :
    ‖x.evaluate f t‖ ≤ (x.envelope s k : ℝ) := by
  have hn := norm_nonneg t
  have le := ht.trans (eps_unit s)
  unfold evaluate
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ r ∈ range (x.i+1),
        ((if r = k then (x.coeff k:ℝ) else 0) + (eps s:ℝ) * x.coeff r) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,Complex.norm_natCast,norm_pow]
      by_cases e : i = k
      · subst i
        rw [ite_eq_left rfl]
        apply le_add_of_le_of_nonneg
        · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hn le)
        exact mul_nonneg (hn.trans ht) (by positivity)
      rw [ite_eq_right e,zero_add,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (pow_le_pow_of_le_one hn le (hf i (Nat.le_of_lt_succ (mem_range.mp hi)) e))
        (by simpa using ht)
    _ = _ := by
      rw [sum_add_distrib,← mul_sum]
      simp [envelope,totalCoeff,indices,list_range_sum,show k < x.i+1 by omega]

theorem direct_bound (x : Slot) {t : ℂ} (h : ‖t‖ ≤ (eps s:ℝ)) :
    ‖x.direct t‖ ≤ (x.envelope s 0 : ℝ) :=
  envelope_bound x h id 0 (Nat.zero_le _) (fun _ _ ne => Nat.pos_of_ne_zero ne)

theorem reversed_bound (x : Slot) {t : ℂ} (h : ‖t‖ ≤ (eps s:ℝ)) :
    ‖x.reversed t‖ ≤ (x.envelope s x.i : ℝ) :=
  envelope_bound x h (fun i => x.i-i) x.i le_rfl (fun _ hi ne => by omega)

theorem arch_bound (hx : x ∈ s.slots) {u : ℂ} (h : ‖u^12‖ ≤ (eps s:ℝ)) :
    ‖u^x.k * x.direct (u^12)‖^2 + ‖x.reversed (u^12)‖^2 ≤ (x.archSq s:ℝ) := by
  have hk := ranges hx
  unfold archSq
  rw [add_comm,norm_mul,mul_pow]
  push_cast
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (reversed_bound x h) 2)
    (mul_le_mul (root_power_bound h (by omega : 0 < x.k))
      (pow_le_pow_left₀ (norm_nonneg _) (direct_bound x h) 2)
      (by positivity) (by unfold epsSixth; positivity))

theorem arch_log (hx : x ∈ s.slots) {u : ℂ} (hu : u ≠ 0) (h : ‖u^12‖ ≤ (eps s:ℝ)) :
    log (‖u^x.k * x.direct (u^12)‖^2 + ‖x.reversed (u^12)‖^2) / 2 ≤
      log (x.archSq s) / 2 := by
  have hp := norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero x.k hu) (direct_ne_zero hx h))
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (arch_bound hx h)) (by norm_num)

end Slot

noncomputable def arch (s : Size) : ℝ :=
  (s.slots.map fun x => (x.mass s:ℝ) * (log (x.archSq s)/2)).sum

def archHi (s : Size) : ℚ :=
  (s.slots.map fun x => x.mass s * (Directed.hi (x.archSq s)/2)).sum

theorem arch_upper (s : Size) : arch s ≤ (archHi s:ℝ) := by
  unfold arch archHi
  rw [rat_sum]
  apply map_bound
  intro x hx
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Directed.bounds _).2 (by norm_num))
    (by exact_mod_cast (Slot.mass_pos hx).le)

#print axioms Slot.arch_log
#print axioms arch_upper
end ErdosWoods.Comparison.Four.Spectral
