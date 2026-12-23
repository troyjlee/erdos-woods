import Three.Blocks.Parts
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max

/-!
# Choosing one row for all primes at once

A weighted version of the six-block lemma of Hexagon 2612.05329v1.
A single argument now applies to all tables of denominations.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Blocks
open Finset

def primes (n : ℕ) := n.primeFactors.prod id

structure Catalogue where
  last : ℕ
  rows : ℕ
  active : 0 < rows
  weight : Fin rows → Fin (last+1) → ℕ
  budget : ℕ
  cap : budget ≤ 165
  valid : ∀ k, weight k 0 = 1 ∧ StrictMono (weight k) ∧ (∑ j, weight k j) ≤ budget
  count : Fin rows → ℕ → Fin (last+1) → ℕ
  represent : ∀ k e, (∑ i, weight k i * count k e i) = e
  copies : Fin rows → ℕ
  loss : ℕ
  gain : ℕ
  sum_copies : ∑ k, copies k = loss + gain
  total : ∀ e, (∑ k, copies k * ∑ i, count k e i) ≤ loss * e + gain
  floor : ℕ

namespace Catalogue

variable (T : Catalogue) {n : ℕ}

abbrev RowAt := Fin T.rows
abbrev SlotAt := Fin (T.last+1)

theorem positive (k : T.RowAt) (i : T.SlotAt) : 0 < T.weight k i :=
  (T.valid k).1.symm.le.trans ((T.valid k).2.1.monotone (Fin.zero_le i))

def group (n : ℕ) (k : T.RowAt) (j : T.SlotAt) :=
  ∏ p ∈ n.primeFactors, p ^ T.count k (n.factorization p) j

def primary (k : T.RowAt) (B : T.SlotAt → ℕ) := ∏ j, B j ^ T.weight k j
def repeated (k : T.RowAt) (B : T.SlotAt → ℕ) := ∏ j, B j ^ (T.weight k j - 1)

theorem reconstruct (hn : n ≠ 0) (k : T.RowAt) : T.primary k (T.group n k) = n := by
  unfold primary group
  simp only [← prod_pow,← pow_mul]
  rw [prod_comm]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  -- The outer product on the right is the prime factorization.
  apply prod_congr rfl
  intro p _
  rw [prod_pow_eq_pow_sum]
  congr 1
  simpa only [mul_comm] using T.represent k (n.factorization p)

theorem split_product (k : T.RowAt) (B : T.SlotAt → ℕ) :
    T.primary k B = T.repeated k B * ∏ j, B j := by
  unfold primary repeated
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← pow_succ,Nat.sub_add_cancel (T.positive k j)]

private theorem bound (hn : n ≠ 0) :
    (∏ k, (∏ j, T.group n k j) ^ T.copies k) ≤ n ^ T.loss * (primes n)^T.gain := by
  have flat (k : T.RowAt) :
      (∏ j, T.group n k j) ^ T.copies k =
        ∏ p ∈ n.primeFactors, p^(T.copies k * ∑ j, T.count k (n.factorization p) j) := by
    simp only [group]
    rw [prod_comm,← prod_pow]
    refine prod_congr rfl fun p _ => ?_
    rw [prod_pow_eq_pow_sum,← pow_mul,mul_comm]
  simp only [flat]
  rw [prod_comm]
  conv_rhs => lhs; lhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  unfold primes
  rw [← prod_pow,← prod_pow,← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  rw [prod_pow_eq_pow_sum,id,← pow_mul,← pow_add,mul_comm (n.factorization p)]
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (T.total _)

theorem blocks (hn : 0 < n) :
    ∃ k : T.RowAt, ∃ B : T.SlotAt → ℕ, (∀ i, 0 < B i) ∧ T.primary k B = n ∧
      n^T.gain ≤ primes n ^ T.gain * T.repeated k B ^ (T.loss + T.gain) := by
  obtain ⟨k,_,least⟩ := exists_min_image (univ : Finset T.RowAt)
    (fun a => ∏ j, T.group n a j) ⟨⟨0,T.active⟩, mem_univ _⟩
  have low : (∏ j, T.group n k j)^(T.loss + T.gain) ≤ n ^ T.loss * (primes n)^T.gain := by
    apply le_trans _ (T.bound hn.ne')
    rw [← T.sum_copies,← prod_pow_eq_pow_sum]
    exact prod_le_prod fun a ha => Nat.pow_le_pow_left (least a ha) _
  refine ⟨k,T.group n k,fun i => prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _),T.reconstruct hn.ne' k,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn T.loss)
  calc
    n^T.loss * n^T.gain = n^(T.loss+T.gain) := (pow_add ..).symm
    _ = (T.repeated k (T.group n k) * ∏ j, T.group n k j)^(T.loss+T.gain) := by
      rw [← T.split_product, T.reconstruct hn.ne']
    _ = (∏ j, T.group n k j)^(T.loss+T.gain) * T.repeated k (T.group n k)^(T.loss+T.gain) := by
      rw [mul_pow,mul_comm]
    _ ≤ n^T.loss * (primes n)^T.gain * T.repeated k (T.group n k)^(T.loss+T.gain) :=
      Nat.mul_le_mul_right _ low
    _ = _ := mul_assoc ..

theorem divides (k : T.RowAt) (B : T.SlotAt → ℕ) : T.repeated k B ∣ T.primary k B :=
  ⟨_,T.split_product k B⟩

end Catalogue

def six : Catalogue where
  budget := 35
  cap := by decide
  last := 5
  rows := 10
  active := by decide
  weight := weight
  valid := valid
  count := count
  represent := represent
  copies := fun _ => 1
  loss := 1
  gain := 9
  sum_copies := by decide +kernel
  total e := by simpa using total e
  floor := 179963

abbrev group := six.group
abbrev primary := six.primary
abbrev repeated := six.repeated

theorem six_blocks {n : ℕ} (hn : 0 < n) :
    ∃ k : Row, ∃ B : Slot → ℕ, (∀ i, 0 < B i) ∧ primary k B = n ∧
      n^9 ≤ primes n ^ 9 * repeated k B ^ 10 :=
  six.blocks hn

#print axioms six_blocks
end ErdosWoods.Three.Blocks
