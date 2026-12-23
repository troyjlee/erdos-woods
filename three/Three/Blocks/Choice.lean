import Three.Blocks.Parts
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max

/-!
# Choosing one row for all primes at once

An integer form of the six-block lemma of Hexagon 2612.05329v1.
The repeated part in the selected decomposition captures at least
nine tenths of the logarithmic weight outside the radical.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Blocks
open Finset

def group (n : ℕ) (k : Row) (j : Slot) :=
  ∏ p ∈ n.primeFactors, p ^ count k (n.factorization p) j

def primary (k : Row) (B : Slot → ℕ) := ∏ j, B j ^ weight k j
def repeated (k : Row) (B : Slot → ℕ) := ∏ j, B j ^ (weight k j - 1)
def primes (n : ℕ) := n.primeFactors.prod id

variable {n : ℕ}

theorem reconstruct (hn : n ≠ 0) (k : Row) : primary k (group n k) = n := by
  unfold primary group
  simp only [← prod_pow,← pow_mul]
  rw [prod_comm]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  -- The outer product on the right is the prime factorization.
  apply prod_congr rfl
  intro p _
  rw [prod_pow_eq_pow_sum]
  congr 1
  simpa only [mul_comm] using represent k (n.factorization p)

theorem split_product (k : Row) (B : Slot → ℕ) :
    primary k B = repeated k B * ∏ j, B j := by
  unfold primary repeated
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← pow_succ,Nat.sub_add_cancel (positive k j)]

private theorem bound (hn : n ≠ 0) :
    (∏ k, ∏ j, group n k j) ≤ n * (primes n)^9 := by
  have flat (k : Row) :
      (∏ j, group n k j) = ∏ p ∈ n.primeFactors, p^(∑ j, count k (n.factorization p) j) := by
    simp only [group]
    rw [prod_comm]
    exact prod_congr rfl fun _ _ => (prod_pow_eq_pow_sum ..)
  simp only [flat]
  rw [prod_comm]
  conv_rhs => lhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  unfold primes
  rw [← prod_pow,← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  rw [prod_pow_eq_pow_sum,id,← pow_add]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (total _)

theorem six_blocks (hn : 0 < n) :
    ∃ k : Row, ∃ B : Slot → ℕ, (∀ i, 0 < B i) ∧ primary k B = n ∧
      n^9 ≤ primes n ^ 9 * repeated k B ^ 10 := by
  obtain ⟨k,_,least⟩ := exists_min_image (univ : Finset Row)
    (fun a => ∏ j, group n a j) univ_nonempty
  have low : (∏ j, group n k j)^10 ≤ n * (primes n)^9 := by
    apply le_trans _ (bound hn.ne')
    have h := prod_le_prod (s:=univ) least
    simpa using h
  refine ⟨k,group n k,fun i => prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _),reconstruct hn.ne' k,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * n^9 = n^10 := (pow_succ' n 9).symm
    _ = (repeated k (group n k) * ∏ j, group n k j)^10 := by
      rw [← split_product, reconstruct hn.ne']
    _ = (∏ j, group n k j)^10 * repeated k (group n k)^10 := by rw [mul_pow,mul_comm]
    _ ≤ n * (primes n)^9 * repeated k (group n k)^10 := Nat.mul_le_mul_right _ low
    _ = _ := mul_assoc ..

#print axioms six_blocks
end ErdosWoods.Three.Blocks
