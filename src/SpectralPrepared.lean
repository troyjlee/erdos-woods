import SpectralJointAccount

/-!
# Prepared presentations with label-independent scalar outputs
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}
variable [Fintype X] [Fintype ι] {α β : Type} [Fintype α] [Fintype β]
  {P : Extension X Y ι K d Z} {c : X → X → ℝ} {n : ℕ} {u a b L : ℝ}
  {A : Scene E X α} {B : Scene E X β}
  {W : Set (AbsoluteValue E ℝ)} {F : Recipe A B}


def Prepared (P : Extension X Y ι K d Z) (c : X → X → ℝ)
    (W : Set (AbsoluteValue E ℝ)) (G : Recipe A B) (n : ℕ) (L u : ℝ) :=
  ∃ (F : Recipe A B) (s : X → F.Out → ℕ), G = F.sortPairs s ∧
    Account P c W F n L u ∧ ∀ i, P.Twin (fun x => F.output x i) (fun x => s x i)

theorem Account.prepare (h : Account P c W F n L u) :
    ∃ G : Recipe A B, Prepared P c W G n L u := by
  choose y hy using h.all_outputs
  exact ⟨_,F,fun x i => y i x,rfl,h,hy⟩

namespace Prepared
variable {G : Recipe A B} (h : Prepared P c W G n L u)
include h

theorem all_inputs (i : G.In) :
    P.Offered (fun x => G.input x i) ∨ P.Residual (fun x => G.input x i) := by
  obtain ⟨F,s,rfl,hF,hs⟩ := h
  change F.In ⊕ F.Out at i
  rcases i with i|i
  · exact Or.inl (hF.all_inputs i)
  · exact Or.inr (hs i).second

theorem fixed (i : G.Out) : P.Fixed (fun x => G.output x i) := by
  obtain ⟨F,s,rfl,hF,hs⟩ := h
  change F.Out ⊕ F.Out at i
  rcases i with i|i
  · exact (hs i).lower
  · exact (hs i).upper

theorem input_count : Fintype.card G.In ≤ (2*n) * Fintype.card ι := by
  obtain ⟨F,s,rfl,hF,hs⟩ := h
  change Fintype.card (F.In ⊕ F.Out) ≤ _
  rw [Fintype.card_sum,mul_assoc,two_mul]
  exact add_le_add hF.input_count hF.output_count

theorem bound (w : AbsoluteValue E ℝ) (hw : w ∈ W) : G.Bounded w (L * 2) := by
  obtain ⟨F,s,rfl,hF,hs⟩ := h
  exact F.sorted_bound s (hF.absolute w hw)

theorem combined (f g : (X → ℕ) → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ t, P.Offered t → f t ≤ a + P.charge t * a + Cost.form c t)
    (hg : ∀ q r, P.Twin q r →
      f r + g (fun x => min (q x) (r x)) + g (fun x => max (q x) (r x)) ≤
        b - Cost.form c q) :
    G.inputs f + G.outputs g ≤ (2*n:ℝ) * Fintype.card ι * (a+b) + u := by
  obtain ⟨F,s,rfl,hF,hs⟩ := h
  exact hF.combined hs f g ha hb hf hg

#print axioms combined
#print axioms fixed
end Prepared
end ErdosWoods.Comparison.Orders.Filtration
