module

public import Grid.Comparison.FourCharges
public import Grid.Comparison.FourSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted spectral inputs and their consequences

`Weighted` specifies the finite tables needed from a weighted version of
Proposition 4 of Hexagon 2612.04228v2. Only the spectral inequalities and
the numerical enclosures producing those tables are assumed here.
The comparison with a uniform payment per prime is proved in Lean.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four

open Finset Real

namespace Charges

def big (C : Charges) (t y p : ℕ) : ℝ :=
  if 5 ≤ p then C.largeSum t y p else 0

/-- Upper bound on the weighted log height from a particular row.
The constants include the directed rounding of the analytic expressions. -/
def Weighted (C : Charges) (P : Profile) (t y : ℕ) : Prop :=
  ∀ i e j f, AtSite y 2 i e → AtSite y 3 j f →
    P.height * log y ≤ (C.base:ℝ) +
      C.small 2 i (bin 2 e) * log 2 + C.small 3 j (bin 3 f) * log 3 +
      ∑ p ∈ (block y).primeFactors, C.big t y p * log p

private theorem charge_sum (v : ℕ → ℝ) (s : Finset ℕ) (a b : ℝ) (h2 : 2 ∈ s) (h3 : 3 ∈ s) :
    (∑ p ∈ s, (v p + (if p = 2 then a else 0) + (if p = 3 then b else 0)) * log p) =
    (∑ p ∈ s, v p * log p) + a * log 2 + b * log 3 := by
  simp [add_mul, sum_add_distrib, ite_mul, h2, h3]

theorem Weighted.estimate {C : Charges} {P : Profile} {t y : ℕ}
    (hw : C.Weighted P t y) (ok : C.Accepted P t) (hy : 0 < y) : P.Estimate t y := by
  obtain ⟨i,e,hi⟩ := at_two hy
  obtain ⟨j,f,hj⟩ := at_three hy
  let a : ℝ := C.small 2 i (bin 2 e) - (C.extra2 : ℝ)
  let b : ℝ := C.small 3 j (bin 3 f) - (C.extra3 : ℝ)
  refine ⟨fun p => C.big t y p + (if p=2 then a else 0) + (if p=3 then b else 0), ?_, ?_⟩
  · rw [charge_sum _ _ _ _ (small_mem hy Nat.prime_two hi) (small_mem hy Nat.prime_three hj)]
    unfold a b
    linarith only [hw i e j f hi hj, ok.fees]
  · intro p hp
    have h : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have h1 := (Nat.prime_of_mem_primeFactors hp).two_le
      have h4 : p ≠ 4 := by
        intro eq
        subst p
        exact (by decide : ¬ Nat.Prime 4) (Nat.prime_of_mem_primeFactors hp)
      omega
    rcases h with rfl | rfl | large
    · simpa [weightSum, big, a, extra] using ok.2.1.bound hi
    · simpa [weightSum, big, b, extra] using ok.2.2.1.bound hj
    · simpa [weightSum, big, large, show p ≠ 2 by omega, show p ≠ 3 by omega] using
        ok.2.2.2.bound hp large

end Charges

namespace Band

/-- The table length and all tests are decidable. -/
def checked : List Band → List Charges → Bool
  | [], [] => true
  | b :: bs, c :: cs => decide (c.Accepted b.price b.depth) && checked bs cs
  | _, _ => false

def Weighted : ℕ → List Band → List Charges → Prop
  | _, [], [] => True
  | L, b :: bs, c :: cs =>
    (∀ y, L ≤ y → b.InRange y → c.Weighted b.price b.depth y) ∧ Weighted b.next bs cs
  | _, _, _ => False

theorem estimates_of_weighted {k L : ℕ} {bs : List Band} {cs : List Charges}
    (h : Weighted L bs cs) (ok : checked bs cs = true)
    (ranges : valid k L bs = true) : Estimates L bs := by
  induction bs generalizing L cs with
  | nil => simp [Estimates]
  | cons b bs ih =>
    cases cs with
    | nil => simp [checked] at ok
    | cons c cs =>
      simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ranges
      rw [Weighted] at h
      rw [Estimates]
      have loL := ranges.1.1
      refine ⟨fun y lo hi => (h.1 y lo hi).estimate ok.1 (by omega), ?_⟩
      have rest := ranges.2
      split at rest
      · cases bs with
        | nil => simp [Estimates]
        | cons => simp at rest
      · rw [Bool.and_eq_true] at rest
        exact ih h.2 ok.2 rest.2

end Band
end ErdosWoods.Comparison.Four
