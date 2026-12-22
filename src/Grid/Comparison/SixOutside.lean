module

public import Grid.Comparison.SixRounded
public import Grid.Comparison.SixShareSum
import Mathlib.Tactic.Positivity

/-!
# Enlarging the set of primes

The local volume calculation can use any finite set of primes containing
the block support. In particular this set can also include the primes
used for shared gains. The extra primes carry no local losses.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset Real
variable {y p : ℕ} {A : Finset ℕ}

theorem large_outside (hy : 0 < y) (hp : p.Prime) (hn : p ∉ support y) : 5 ≤ p := by
  rcases small_or_large hp with rfl|rfl|h
  · obtain ⟨_,_,h⟩ := at_two hy
    exact absurd (small_mem hy hp h) hn
  · obtain ⟨_,_,h⟩ := at_three hy
    exact absurd (small_mem hy hp h) hn
  exact h

theorem exponents_outside (hy : 0 < y) (hp : p.Prime) (hn : p ∉ support y) (j : Row) :
    (Row.ratio y j).exponents p = (0,0) := by
  have l := large_outside hy hp hn
  have h (i : ℕ) (hi : i < 4) : vals y p i = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hn (Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (term_dvd_block y hi), by unfold block; positivity⟩)
  rw [Row.exponents hy hp]
  cases j <;> simp [places,remaining,removed,show p ≠ 3 by omega,
    h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]

theorem z_subset (hy : 0 < y) (j : Row) :
    (Row.ratio y j).z.primeFactors ⊆ support y := by
  intro p hp
  by_contra hn
  have h := exponents_outside hy (Nat.prime_of_mem_primeFactors hp) hn j
  exact (Finsupp.mem_support_iff.mp hp) (congrArg Prod.fst h)

theorem log_complement (hy : 0 < y) (j : Row) (sub : support y ⊆ A)
    (prime : ∀ p ∈ A, Nat.Prime p) :
    (∑ p ∈ A, (((Row.ratio y j).exponents p).1:ℝ) * log p) =
      log (Row.ratio y j).z := by
  let z := (Row.ratio y j).z
  have hz : 0 < z := (Row.primitive hy j).2.2.1
  have eq : z = ∏ p ∈ A, p ^ z.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hz.ne').trans ?_
    apply prod_subset ((z_subset hy j).trans sub)
    intro p _ hn
    rw [show z.factorization p = 0 from Finsupp.notMem_support_iff.mp hn,pow_zero]
  change (∑ p ∈ A, (z.factorization p:ℝ) * log p) = log z
  conv_rhs => rw [eq,Nat.cast_prod]
  simp only [Nat.cast_pow]
  have hne (i : ℕ) (hi : i ∈ A) : (i:ℝ)^z.factorization i ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (prime i hi).ne_zero)
  rw [log_prod hne]
  simp only [log_pow]

noncomputable def spent (s : Size) (y : ℕ) (j : Row) (p : ℕ) : ℝ :=
  localLoss s j p ((Row.ratio y j).exponents p) * log p +
    refundAt y p j * correction s p

theorem spent_outside (hy : 0 < y) (hp : p.Prime) (hn : p ∉ support y)
    (s : Size) (j : Row) : spent s y j p = 0 := by
  have hl := large_outside hy hp hn
  simp [spent,refundAt,exponents_outside hy hp hn,localLoss,measured,unmeasuredFloor,hl]

theorem spent_sum (hy : 0 < y) (sub : support y ⊆ A)
    (prime : ∀ p ∈ A, Nat.Prime p) (s : Size) (j : Row) :
    ∑ p ∈ A, spent s y j p = ∑ p ∈ support y, spent s y j p :=
  (sum_subset sub (fun _ hm hn => spent_outside hy (prime _ hm) hn s j)).symm

end ErdosWoods.Comparison.Four.Spectral
