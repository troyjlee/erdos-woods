import Match.SmallGapScan

/-!
# Combining bounded multiplier intervals

Pass the result of each kernel calculation through a proposition
indexed by the base, starting index and depth. Joining two proofs
then only compares these indices. It never has to reduce a test
over the union of the intervals.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.SmallGap

structure Passed (p t n : ℕ) : Prop where
  ok : segment p t n = true

theorem join {p t n : ℕ} (a : Passed p t n)
    (b : Passed p (t+2^n) n) : Passed p t (n+1) := by
  constructor
  rw [segment]
  exact Bool.and_eq_true _ _ |>.mpr ⟨a.ok,b.ok⟩

theorem completed {p n : ℕ} (h : Passed p 0 n) (size_eq : size p = n) :
    clear p = true := by
  rw [clear,size_eq]
  split
  · exact h.ok
  · rfl

end ErdosWoods.Three.SmallGap
