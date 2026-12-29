import Three.BeneluxTightTraversal

/-! Kernel evaluation of the three consecutive ranges of cube bases. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Tight.Traversal

private def block (b : ℕ) : Bool :=
  (List.range 19).all fun i => check (b+i)

section
set_option maxRecDepth 400000
set_option maxHeartbeats 0

private theorem part₀ : block 2 = true := by decide +kernel
private theorem part₁ : block 21 = true := by decide +kernel
private theorem part₂ : block 40 = true := by decide +kernel
end

private theorem range_checked {b c : ℕ} (h : block b = true) (l : b ≤ c) (u : c < b+19) :
    check c = true := by
  simpa only [Nat.add_sub_of_le l] using
    List.all_eq_true.mp h (c-b) (List.mem_range.mpr (by omega))

theorem checked {c : ℕ} (l : 2 ≤ c) (u : c ≤ 58) : check c = true := by
  by_cases h : c < 21
  · exact range_checked part₀ l h
  by_cases h' : c < 40
  · exact range_checked part₁ (by omega) h'
  exact range_checked part₂ (by omega) (by omega)

end ErdosWoods.Three.Benelux.Tight.Traversal
