module

public import Grid.Comparison.ScreenCompute

/-!
# Square and cube residue tests

The masks only have to contain all residues of powers. Missing a mask
rules out a perfect power. Hitting one need not certify a perfect power.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Screen

private def table (k m bits : Nat) : Nat → Bool
  | 0 => true
  | i+1 => !(miss (i^k) m bits) && table k m bits i

private theorem table_spec {k m bits r : Nat} (h : table k m bits r = true)
    (i : Nat) (hi : i < r) : miss (i^k) m bits = false := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [table, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases e : i = r
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

private theorem residue {n k m bits : Nat} (pos : 0 < m)
    (check : table k m bits m = true) :
    miss (n^k) m bits = false := by
  have hit := table_spec check (n%m) (Nat.mod_lt _ pos)
  unfold miss at hit ⊢
  rw [Nat.pow_mod n k m]
  exact hit

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem square_hits (n : Nat) : nonSquare (n^2) = false := by
  simp only [nonSquare, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals apply residue <;> decide +kernel

private theorem cube_hits (n : Nat) : nonCube (n^3) = false := by
  simp only [nonCube, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals apply residue <;> decide +kernel

theorem lower_square {n : Nat} (h : 12960000 ≤ n^2) : lower (n^2) = 3600 := by
  simp only [lower, Nat.ble_eq.mpr h, Bool.cond_true, square_hits, Bool.false_and, Bool.or_false]
  rw [residue (by decide +kernel) (by decide +kernel)]
  rfl

theorem lower_cube {n : Nat} (h : 12960000 ≤ n^3) : lower (n^3) = 3600 := by
  simp only [lower, Nat.ble_eq.mpr h, Bool.cond_true, cube_hits, Bool.and_false, Bool.or_false]
  rw [residue (by decide +kernel) (by decide +kernel)]
  rfl

end ErdosWoods.Comparison.Four.Screen
