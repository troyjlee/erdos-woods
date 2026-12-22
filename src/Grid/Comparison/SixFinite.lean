module

public import Grid.Comparison.SixPowers
import Mathlib.Tactic.Positivity

/-!
# Finite quadratic fee

The equal-shift contact is counted once. Unequal shifts are directed
by frequency. At 2 and 3 all four column pairs occur at half weight;
elsewhere the prime power preserves or exchanges the two embeddings.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
namespace Finite
open Real Contacts

def square (s : Size) (k : ℕ) : ℚ :=
  ((column s k).map fun I => (I.order:ℚ)^2 * I.length).sum

def base (s : Size) : ℚ := (square s 1 + square s 5)/4 + T s 1 5 1 / 2

def pair (s : Size) (p q : ℕ) : ℚ :=
  if p ≤ 3 then (T s 1 1 q + T s 1 5 q + T s 5 1 q + T s 5 5 q) / 2
  else if q%12 = 1 ∨ q%12 = 11 then T s 1 1 q + T s 5 5 q
  else T s 1 5 q + T s 5 1 q

def shiftCost (s : Size) (v : ℕ × ℕ) : ℚ := pair s v.1 (v.1^v.2) / 2

noncomputable def total (s : Size) : ℝ :=
  (base s:ℝ) * (log 2 + log 3/2) +
    ((Contacts.powers s).map fun v => (shiftCost s v:ℝ) * log v.1).sum

def totalHi (s : Size) : ℚ :=
  base s * (Directed.hi 2 + Directed.hi 3/2) +
    ((Contacts.powers s).map fun v => shiftCost s v * Directed.hi v.1).sum

theorem square_nonneg (s : Size) {k : ℕ} (hk : k = 1 ∨ k = 5) : 0 ≤ square s k := by
  apply Contacts.sum_nonneg
  intro i hi
  exact mul_nonneg (sq_nonneg _) ((column_check s hk).2 i hi).pos.le

theorem base_nonneg (s : Size) : 0 ≤ base s := by
  have a := square_nonneg s (.inl rfl)
  have b := square_nonneg s (.inr rfl)
  have c := T_nonneg s (.inl rfl) (.inr rfl) (by decide : 0 < 1)
  unfold base
  positivity

theorem shiftCost_nonneg (s : Size) {v : ℕ × ℕ} (hv : v ∈ Contacts.powers s) : 0 ≤ shiftCost s v := by
  obtain ⟨p,e⟩ := v
  have h := pow_pos (powers_mem.mp hv).1.pos e
  have a := T_nonneg s (.inl rfl) (.inl rfl) h
  have b := T_nonneg s (.inl rfl) (.inr rfl) h
  have c := T_nonneg s (.inr rfl) (.inl rfl) h
  have d := T_nonneg s (.inr rfl) (.inr rfl) h
  simp only [shiftCost,pair]
  split_ifs <;> positivity

theorem total_upper (s : Size) : total s ≤ (totalHi s:ℝ) := by
  unfold total totalHi
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,rat_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast base_nonneg s)
    apply add_le_add
    · simpa using (Directed.bounds 2).2
    exact div_le_div_of_nonneg_right (by simpa using (Directed.bounds 3).2) (by norm_num)
  refine map_bound _ ?_
  intro v hv
  rw [Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using (Directed.bounds (v.1:ℚ)).2)
    (by exact_mod_cast shiftCost_nonneg s hv)

#print axioms total_upper
end Finite
end ErdosWoods.Comparison.Four.Spectral
