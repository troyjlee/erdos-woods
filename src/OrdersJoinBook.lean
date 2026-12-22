import OrdersRunPrice

/-!
# Independent packets with possibly different marker histories

Combining independent histories and appending a shared schedule commute
after summing any additive contribution from individual markers.
-/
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
variable (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε)

variable (U : α → Book Unit χ)

/-- Disjoint union of marker families, retaining the packet index. -/
def join (U : α → Book Unit χ) : Book α χ where
  Index := Σ i, (U i).Index
  entry z := (z.1,(U z.1).spot z.2)

def empty (α χ : Type) : Book α χ where
  Index := Empty
  entry := Empty.elim

variable {G : Type} [AddCommMonoid G]

def collect (f : α → χ → G) := ∑ z, f (B.entry z).1 (B.spot z)

theorem collect_join (f : α → χ → G) :
    (join U).collect f = ∑ i, (U i).collect (fun _ => f i) := by
  change (∑ j : Σ i, (U i).Index, f j.1 ((U j.1).spot j.2)) = _
  rw [Fintype.sum_sigma]
  rfl

theorem collect_add (P : Operation K D s χ) (f : α → χ → G) :
    (B.add P).collect f = B.collect f + ∑ i, ∑ z : P.cells, f i z := by
  let g := fun u : B.Index ⊕ α × P.cells =>
    f ((B.add P).entry u).1 ((B.add P).spot u)
  change ∑ u, g u = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

theorem collect_run (L : Steps K D s χ) (f : α → χ → G) :
    (run L (join U)).collect f =
      (join fun i => run L (U i)).collect f := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L P ih =>
    simp only [run_append,run,collect_add,ih,collect_join,Finset.sum_add_distrib,
      Fintype.sum_unique]

theorem run_length (L : Steps K D s χ) :
    (run L (join U)).length S = ∑ i, (run L (U i)).length S := by
  have := collect_run U L fun _ z => (S.band z).len
  rw [collect_join] at this
  exact this

omit [Finite X] [Nonempty X] in
theorem run_marks (R : α → Raw K b A q) (L : Steps K D s χ) (t : ℝ) :
    marks R ((run L (join U)).family S w he) t =
      marks R ((join fun i => run L (U i)).family S w he) t :=
  collect_run U L fun i z => (R i).line (S.leaf z) (S.label z) (S.physical w he z) t

theorem before_join (h : ∀ i, (U i).Before S L) : (join U).Before S L :=
  fun z => h z.1 z.2

#print axioms collect_run
end Book
end ErdosWoods.Comparison.Orders.Tree
