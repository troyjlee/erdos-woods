import SpectralProcess
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Inserting a finite sequence of grades at the selected block

A strictly increasing shift moves the old scalar outputs out of
the way of the new block grades. No ordering of the input packets is
required.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Sum
open scoped Classical
variable {ι κ J : Type} [Fintype κ]

def below (m : κ → ℤ) (i j : κ) := m j < m i

namespace Grade
variable (m : κ → ℤ)

def gap : ℕ := ∑ k, (m k).natAbs

def shift (z : ℤ) := if z < 0 then z - (gap m : ℤ) else z + (gap m : ℤ)

def insert (l : J → ℤ) : κ ⊕ J → ℤ := Sum.elim m (shift m ∘ l)

theorem bound (k : κ) : (m k).natAbs ≤ gap m :=
  single_le_sum (f:=fun k => (m k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)

theorem mono : StrictMono (shift m) := by
  intro a b hab
  unfold shift
  split_ifs <;> omega

theorem left {z : ℤ} (hz : z < 0) (k : κ) : shift m z < m k := by
  have := bound m k
  rw [shift,ite_eq_left hz]
  omega

theorem right {z : ℤ} (hz : 0 < z) (k : κ) : m k < shift m z := by
  have := bound m k
  rw [shift,ite_eq_right hz.not_gt]
  omega

theorem embed (l : J → ℤ) {i j : ι ⊕ J} {k h : κ ⊕ J}
    (first : (∀ a, i = inr a → k = inr a) ∧ (∀ a, k = inr a → i = inr a))
    (last : (∀ a, j = inr a → h = inr a) ∧ (∀ a, h = inr a → j = inr a))
    (hp : prior l i j) : below (insert m l) k h := by
  rcases i with i|i
  · rcases k with k|k
    · rcases j with j|j
      · exact False.elim ((lt_irrefl (0:ℤ)) hp)
      · rw [last.1 j rfl]
        exact left m (z:=l j) hp k
    · cases first.2 k rfl
  · rw [first.1 i rfl]
    rcases j with j|j
    · rcases h with h|h
      · exact right m (z:=l i) hp h
      · cases last.2 h rfl
    · rw [last.1 j rfl]
      exact mono m (a:=l j) (b:=l i) hp

#print axioms embed
end Grade
end ErdosWoods.Comparison.Orders.Filtration
