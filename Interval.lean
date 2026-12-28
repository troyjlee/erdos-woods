import Three.MeanScale.Main
import Large

/-!
# The interval left by the three-term estimates

The lower endpoint concerns the larger start y.
The logarithmic and double-exponential bounds concern its centre y + 1.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2600
namespace ErdosWoods.Three
open Real

theorem ordered_interval {x y : ℕ} (lt : x < y)
    (inc : ∀ i < 3, (y+i).primeFactors ⊆ (x+i).primeFactors) :
    0 < x ∧ 2^56 < y ∧ log (y+1:ℕ) < (9:ℝ)/16 * 2^219898 ∧ y+1 < 2^(2^219898) := by
  have pos : 0 < x := by
    by_contra! hx
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show y+1 ≠ 1 by omega)
    have hit := Nat.dvd_of_mem_primeFactors (inc 1 (by decide)
      (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    exact hp.not_dvd_one (by simpa [show x = 0 by omega] using hit)
  refine ⟨pos,?_,MeanScale.inclusion x y lt inc, MeanScale.natural x y lt inc⟩
  by_contra! hy
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Threshold.divides lt inc)
  have low := radical_through_56 (pos.trans lt) hy
  change y ≤ Blocks.primes (Blocks.cubic (y+1)) at low
  exact (Nat.sub_lt (pos.trans lt) pos).not_ge (low.trans hd)

/-- The three-term assertion is equivalent to exclusion on this finite interval. -/
theorem ordered_interval_iff :
    (∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y) ↔
      ∀ x y : ℕ, 0 < x → x < y → 2^56 < y → y+1 < 2^(2^219898) →
        ¬ (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) := by
  refine ⟨fun h x y _ lt _ _ same => lt.ne (h x y same), ?_⟩
  intro test
  have bad {x y : ℕ} (lt : x < y)
      (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : False := by
    obtain ⟨pos,lower,_,upper⟩ := ordered_interval lt (fun i hi => (same i hi).symm.subset)
    exact test x y pos lt lower upper same
  intro x y same
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (bad lt same).elim
  · exact eq
  · exact (bad gt fun i hi => (same i hi).symm).elim

#print axioms ordered_interval
#print axioms ordered_interval_iff
end ErdosWoods.Three
