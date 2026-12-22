import SpectralSortPairs
import SpectralAccount

/-!
# Joint accounting for the companion rows

Charge each original source its indicator weight. Treat a
companion source and its two sorted outputs together, so the
common part of their profiles cancels before estimation.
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


namespace Account
variable (h : Account P c W F n L u)
include h

theorem all_outputs (i : F.Out) : P.Pairable (fun x => F.output x i) := by
  let f (r : X → ℕ) := if P.Pairable r then (0:ℝ) else 1
  have he := h.outputs f 0 le_rfl (fun r hr => by simp [f,hr])
  have hl : f (fun x => F.output x i) ≤ F.outputs f :=
    single_le_sum (f:=fun i => f (fun x => F.output x i))
      (by intro j _; unfold f; split <;> simp) (mem_univ i)
  by_contra hn
  exact (zero_lt_one (α:=ℝ)).not_ge (by simpa [f,hn] using hl.trans he)

theorem output_count : Fintype.card F.Out ≤ n * Fintype.card ι := by
  have hh := h.outputs (fun _ => 1) 1 zero_le_one (fun _ _ => le_rfl)
  simp [Recipe.outputs,tally] at hh
  exact_mod_cast hh

theorem source_price (f : (X → ℕ) → ℝ) (ha : 0 ≤ a)
    (hf : ∀ t, P.Offered t → f t ≤ a + P.charge t * a + Cost.form c t) :
    F.inputs f ≤ (2*n:ℝ) * Fintype.card ι * a + F.inputs (Cost.form c) := by
  have hs := h.inputs (fun t => f t - P.charge t * a - Cost.form c t) a ha
    (fun t ht => by linarith only [hf t ht])
  have hp := mul_le_mul_of_nonneg_right h.full ha
  simp only [Recipe.inputs,tally,sum_sub_distrib,← sum_mul] at hs hp ⊢
  linarith only [hs,hp]

theorem pair_price {s : X → F.Out → ℕ}
    (hs : ∀ i, P.Twin (fun x => F.output x i) (fun x => s x i))
    (f g : (X → ℕ) → ℝ) (hb : 0 ≤ b)
    (hg : ∀ q r, P.Twin q r →
      f r + g (fun x => min (q x) (r x)) + g (fun x => max (q x) (r x)) ≤
        b - Cost.form c q) :
    tally s f + (F.sortPairs s).outputs g ≤
      (2*n:ℝ) * Fintype.card ι * b - F.outputs (Cost.form c) := by
  have hp := mul_le_mul_of_nonneg_right
    (show (Fintype.card F.Out:ℝ) ≤ (2*n:ℝ) * Fintype.card ι by
      exact_mod_cast (h.output_count.trans (by rw [mul_assoc];omega))) hb
  have ht := sum_le_sum (s:=univ) fun i _ => hg _ _ (hs i)
  rw [F.sorted_outputs]
  simp only [Recipe.outputs,tally,small,lo,large,hi,sum_add_distrib,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul] at ht ⊢
  linarith only [ht,hp]

theorem combined {s : X → F.Out → ℕ}
    (hs : ∀ i, P.Twin (fun x => F.output x i) (fun x => s x i))
    (f g : (X → ℕ) → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ t, P.Offered t → f t ≤ a + P.charge t * a + Cost.form c t)
    (hg : ∀ q r, P.Twin q r →
      f r + g (fun x => min (q x) (r x)) + g (fun x => max (q x) (r x)) ≤
        b - Cost.form c q) :
    (F.sortPairs s).inputs f + (F.sortPairs s).outputs g ≤
      (2*n:ℝ) * Fintype.card ι * (a+b) + u := by
  have hx := h.source_price f ha hf
  have hy := h.pair_price hs f g hb hg
  rw [Recipe.sorted_inputs]
  linarith only [hx,hy,h.arch]

#print axioms combined
end Account
end ErdosWoods.Comparison.Orders.Filtration
