import OrdersWidthError

/-! # Counting the markers and operations in an ordered schedule -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}


namespace Book
variable (B : Book Unit χ) (S : Cells K s χ)

theorem fresh (hp : Function.Injective B.spot) (h : B.Before S (P :: L)) :
    Function.Injective (B.add P).spot := by
  rintro (i|⟨⟨⟩,u⟩) (j|⟨⟨⟩,w⟩) e
  · exact congrArg Sum.inl (hp e)
  · change B.spot i = w.val at e
    exact ((h i P (by simp) w w.property).ne (congrArg S.pos e.symm)).elim
  · change u.val = B.spot j at e
    exact ((h j P (by simp) u u.property).ne (congrArg S.pos e)).elim
  · exact congrArg (fun z => Sum.inr ((),z)) (Subtype.ext e)

theorem injective (hp : Function.Injective B.spot) (h : B.Before S L)
    (ho : L.Pairwise S.before) : Function.Injective (run L B).spot := by
  induction L generalizing B with
  | nil => exact hp
  | cons P L ih =>
    have hh := List.pairwise_cons.mp ho
    exact ih _ (B.fresh S hp h) (B.before_tail S h hh.1) hh.2

theorem add_count (P : Operation K D s χ) :
    Fintype.card (B.add P).Index = Fintype.card B.Index + P.cells.card := by
  change Fintype.card (B.Index ⊕ (Unit × P.cells)) = _
  simp

theorem steps_le (h : ∀ P ∈ L, P.cells.Nonempty) :
    Fintype.card B.Index + L.length ≤ Fintype.card (run L B).Index := by
  induction L generalizing B with
  | nil => rw [run,List.length_nil,Nat.add_zero]
  | cons P L ih =>
    specialize ih (B.add P) (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
    rw [add_count] at ih
    have := Finset.card_pos.mpr (h P (List.mem_cons_self ..))
    rw [run,List.length_cons]
    omega

end Book
end ErdosWoods.Comparison.Orders.Tree
