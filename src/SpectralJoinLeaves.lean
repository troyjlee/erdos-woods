import SpectralMainRows

/-!
# Use a single choice of leaves when both estimates apply

Where a profile has both descriptions, take the smaller budget.
The resulting realization meets both requirements on the same tree.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Shape Finset
open scoped Classical

variable {X : Type} {W : (X → ℕ) → ℝ} {s : Shape}
  {P Q : (X → ℕ) → Prop} {a b : (X → ℕ) → ℝ}

theorem Realized.select (hp : ∀ q, P q → Realized W s q (a q))
    (hq : ∀ q, Q q → Realized W s q (b q)) :
    ∃ leaf : (X → ℕ) → s.Leaf → X → ℕ,
      (∀ q, P q ∨ Q q → ∀ i x, leaf q i x ≤ 1) ∧
      (∀ q, P q ∨ Q q → ∀ x, ∑ i, leaf q i x = q x) ∧
      (∀ q, P q → ∑ i, W (leaf q i) / s.share i ≤ a q) ∧
      (∀ q, Q q → ∑ i, W (leaf q i) / s.share i ≤ b q) := by
  have h (q : X → ℕ) (h : P q ∨ Q q) :
      ∃ g : s.Leaf → X → ℕ, (∀ i x, g i x ≤ 1) ∧ (∀ x, ∑ i, g i x = q x) ∧
      (P q → ∑ i, W (g i) / s.share i ≤ a q) ∧ (Q q → ∑ i, W (g i) / s.share i ≤ b q) := by
    by_cases p : P q
    · obtain ⟨g,hs,he,hg⟩ := hp q p
      by_cases u : Q q
      · obtain ⟨f,hs',he',hf⟩ := hq q u
        rcases le_total (a q) (b q) with hab|hba
        · exact ⟨g,hs,he,fun _ => hg,fun _ => hg.trans hab⟩
        · exact ⟨f,hs',he',fun _ => hf.trans hba,fun _ => hf⟩
      · exact ⟨g,hs,he,fun _ => hg,fun hu => (u hu).elim⟩
    obtain ⟨f,hs,he,hf⟩ := hq q (h.resolve_left p)
    exact ⟨f,hs,he,fun h => (p h).elim,fun _ => hf⟩
  choose! leaf hs he ha hb using h
  exact ⟨leaf,hs,he,fun q p => ha q (.inl p) p,fun q p => hb q (.inr p) p⟩

#print axioms Realized.select
end ErdosWoods.Comparison.Orders.Null
