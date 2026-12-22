import SpectralPairedScore
import OrdersFace

/-!
# An admissible selected reverse factor
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Paired
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (U : Matrix R R (𝓞 K)) (S : R → ℝ) (h : R → ℝ) (H : ℝ)

variable {M : Matrix R R (𝓞 K)} {A : Type} [Fintype A] {q : A → R → ℕ}
  {f : A → R ≃ R} {B : A → Matrix R R (𝓞 K)}
  {S h H} {ε G : ℝ} {Q : R → ℕ}
  (D : Opposite M S q f B h H ε G Q)

open ErdosWoods.Comparison.Orders.Tree Tree.Tiling Tree.Tiling.Palette
variable {ι : Type} [Fintype ι] {s : Shape} {k : ℕ} {P : Nat.Primes}
  {Z : Mesh ι} {C : Pattern K s k ι} {sym : R ⊕ R → Fin (k+1)}
  {cost : R ⊕ R → ℝ}

variable (hs : ∀ i, 0 < S i) (hS : ∀ i, |log (S i)| ≤ G) (hg : 1 ≤ G)
   (hi : Fintype.card (R ⊕ R) ≤ G) (hH : 0 ≤ H) (hh : Antitone h)
   (hr : ∀ i, h i ∈ Set.Icc 0 H)
   (hc : column Z C sym cost = fun i => log (scales S i))
   (hb : ∀ a l i, multiplicity C sym a l (Sum.inl i) = 0)

theorem priority : ∃ idx : R ⊕ R → ℕ, ∀ i j, j ∈ prior i → idx j < idx i := by
  refine ⟨fun i => (prior i).card,fun i j hij => card_lt_card ⟨?_,?_⟩⟩
  · intro k hk
    exact (mem_prior ..).mpr ((mem_prior ..).mp hk |>.trans ((mem_prior ..).mp hij))
  · intro he
    exact lt_irrefl _ ((mem_prior ..).mp (he hij))

include hb in
omit [Fintype ι] [Fintype R] [LinearOrder R] in
theorem empty (a l) : multiplicity C sym a l =
    credits (fun i => multiplicity C sym a l (Sum.inr i)) := by
  funext i
  cases i with
  | inl i => exact hb a l i
  | inr => rfl

def face (P : Nat.Primes) : Face Z C P sym cost H (4*G^5) where
  op := extend (D.T*M)
  reversible := ⟨_,invertible _⟩
  pred := prior
  prior := priority
  credit := multiplicity C sym
  matched _ _ := ⟨Equiv.refl _,fun _ => rfl⟩
  pivots a l := by
    rw [empty hb a l]
    exact witness _ _ _
  logs := logs (D.T*M) S
  predicts := by
    rw [hc]
    exact predicted _ _ hs
  volume σ := by
    rw [hc,conserve _ _ hs]
    simp [Fintype.sum_sum_type,scales]
  bounded := uniform _ D.height hs hS hg hi
  depth := depth h H
  valid := by
    rintro (i|i)
    · exact ⟨sub_nonneg.mpr (hr i).2,sub_le_self _ (hr i).1⟩
    · exact ⟨le_rfl,hH⟩
  ordered := monotone h H hh hr

omit [Fintype A] in
theorem face_upper (b : ℝ) :
    let F := face D hs hS hg hi hH hh hr hc hb P
    (∑ i, F.depth i * (b + F.profit i)) ≤
      backward (Opposite.logs M S) h H b (fun i => Module.finrank ℚ K * log (Q i))
        (Module.finrank ℚ K * ε) := by
  refine upper D hs (fun i => (hr i).2) b ?_
  intro i
  simp only [Face.profit,face,mass,hb,Nat.cast_zero,mul_zero,sum_const_zero,sub_zero]

#print axioms face_upper

end ErdosWoods.Comparison.Orders.Metric.Paired
