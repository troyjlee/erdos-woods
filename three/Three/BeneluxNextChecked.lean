import Three.BeneluxNextTraversal

/-! Kernel verification of the seven consecutive blocks of thirty cube bases. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Next.Traversal

private def block (b : ℕ) : Bool :=
  (List.range 30).all fun i => check (b+i)

section
set_option maxRecDepth 400000
set_option maxHeartbeats 0

private theorem part₀ : block 2 = true := by decide +kernel
private theorem part₁ : block 32 = true := by decide +kernel
private theorem part₂ : block 62 = true := by decide +kernel
private theorem part₃ : block 92 = true := by decide +kernel
private theorem part₄ : block 122 = true := by decide +kernel
private theorem part₅ : block 152 = true := by decide +kernel
private theorem part₆ : block 182 = true := by decide +kernel
end

private theorem range_checked {b c : ℕ} (h : block b = true) (l : b ≤ c) (u : c < b+30) :
    check c = true := by
  simpa only [Nat.add_sub_of_le l] using
    List.all_eq_true.mp h (c-b) (List.mem_range.mpr (by omega))

theorem checked {c : ℕ} (l : 2 ≤ c) (u : c ≤ 211) : check c = true := by
  by_cases h₀ : c < 32
  · exact range_checked part₀ l h₀
  by_cases h₁ : c < 62
  · exact range_checked part₁ (by omega) h₁
  by_cases h₂ : c < 92
  · exact range_checked part₂ (by omega) h₂
  by_cases h₃ : c < 122
  · exact range_checked part₃ (by omega) h₃
  by_cases h₄ : c < 152
  · exact range_checked part₄ (by omega) h₄
  by_cases h₅ : c < 182
  · exact range_checked part₅ (by omega) h₅
  exact range_checked part₆ (by omega) (by omega)

#print axioms checked
end ErdosWoods.Three.Benelux.Next.Traversal
