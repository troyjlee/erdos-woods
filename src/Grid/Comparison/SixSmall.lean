module

public import Grid.Comparison.SixCosts

/-!
# Reduction of 2-adic and 3-adic losses to six bins

Increasing the distinguished valuation within a bin does not affect
any measured charge. It can only reduce an unmeasured charge. At 3
we retain one extra unit of precision to cover cancellation.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

def bottom (p b : ℕ) : ℕ :=
  if b = 0 then (if p = 2 then 2 else 1)
  else if b = 1 then (if p = 2 then 3 else 2)
  else if b = 2 then (if p = 2 then 4 else 3)
  else if b = 3 then 12 else if b = 4 then 24 else if p = 2 then 60 else 36

def precision (p : ℕ) := if p = 2 then 4 else 2

variable {p i e : ℕ}

set_option maxHeartbeats 1200000 in
theorem bottom_spec (h : Allowed p i e) :
    let b := Charges.bin p e
    b < 6 ∧ ¬(p = 3 ∧ i = 3 ∧ b = 0) ∧ bottom p b ≤ e ∧
      min (precision p + (if p = 3 then 1 else 0)) e =
        min (precision p + (if p = 3 then 1 else 0)) (bottom p b) := by
  have a := h.2
  by_cases hp : p = 2
  · simp [hp, Charges.bin, precision] at a ⊢
    split_ifs <;> norm_num [bottom] <;> omega
  simp [hp, Charges.bin, precision] at a ⊢
  split_ifs <;> norm_num [bottom,hp] <;> omega

private theorem exceptional_eq (C : Calibration) {a b : ℕ}
    (eq : min (precision p) a = min (precision p) b) :
    C.exceptional p a = C.exceptional p b := by
  unfold Calibration.exceptional
  unfold precision at eq
  split_ifs at * <;> first | rfl | omega

private theorem special_le (C : Calibration) (j : Row) {x y : Site}
    (eq : min (precision p) x.1 = min (precision p) y.1)
    (le : y.2 ≤ x.2) (zero : x.2 = 0 ↔ y.2 = 0) :
    C.special p j x ≤ C.special p j y := by
  have hp : 0 < precision p := by unfold precision; split <;> decide
  have h : x.1 = 0 ↔ y.1 = 0 := by omega
  rw [Calibration.special, Calibration.special, if_congr h rfl rfl]
  simp only [zero, exceptional_eq C eq]
  split
  · split
    · exact le_rfl
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left le _)
  exact le_rfl

private theorem support {x y : ℕ → ℕ}
    (eq : ∀ a, min (precision p + (if p = 3 then 1 else 0)) (x a) =
      min (precision p + (if p = 3 then 1 else 0)) (y a)) :
    removed p x = removed p y := by
  have z := eq 0
  unfold removed
  unfold precision at z
  split_ifs at * <;> omega

private theorem adjust_le (C : Calibration) {x y : ℕ → ℕ} (j : Row) (small : p = 2 ∨ p = 3)
    (le : ∀ a, y a ≤ x a)
    (eq : ∀ a, min (precision p + (if p = 3 then 1 else 0)) (x a) =
      min (precision p + (if p = 3 then 1 else 0)) (y a)) :
    C.adjusted p x j ≤ C.adjusted p y j := by
  have e := support eq
  have e' : remaining p x = remaining p y := by rw [remaining,remaining,e]
  have e₀ := eq 0
  have e₁ := eq 1
  have e₂ := eq 2
  have e₃ := eq 3
  have l₀ := le 0
  have l₁ := le 1
  have l₂ := le 2
  have l₃ := le 3
  have cap : removed p y ≤ (if p = 3 then 1 else 0) := by
    unfold removed; split_ifs <;> omega
  simp only [Calibration.adjusted, Calibration.loss, ite_eq_right (by omega : ¬5 ≤ p), e]
  apply Nat.add_le_add_right
  apply special_le
  all_goals
    cases j <;> simp only [places, e, e']
  all_goals
    rcases small with rfl|rfl <;> norm_num [precision] at cap e₀ e₁ e₂ e₃ ⊢ <;> omega

theorem bin_bound (C : Calibration) (w : Weights) (h : Allowed p i e) (hp : p = 2 ∨ p = 3) :
    w.apply (C.adjusted p (pattern p i e)) ≤
      w.apply (C.adjusted p (pattern p i (bottom p (Charges.bin p e)))) := by
  obtain ⟨_,_,le,eq⟩ := bottom_spec h
  apply w.apply_mono
  intro j
  apply adjust_le C j hp
  · intro a
    unfold pattern
    split <;> omega
  intro a
  by_cases h : i = a
  · simpa only [pattern,h,ite_true] using eq
  simp [pattern,h]

end ErdosWoods.Comparison.Four.Spectral
