import OrdersBuilder

/-!
# Accumulated marker families

A marker index records both its packet and a cell. The time of the
cell supplies the physical dilation. We account for its nominal length
without padding, even when distinct cells have equal bands.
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


structure Book (α χ : Type) where
  Index : Type
  [finite : Fintype Index]
  entry : Index → α × χ

attribute [instance] Book.finite

namespace Book
variable (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε)

def spot (i : B.Index) := (B.entry i).2

def family (i : B.Index) : Mark K α s :=
  ⟨(B.entry i).1,S.leaf (B.spot i), S.label (B.spot i),S.physical w he (B.spot i)⟩

def length := ∑ i, (S.band (B.spot i)).len

def capacity (b : Type) [Fintype b] (I : Sector) (t : ℝ) :=
  Fintype.card b * (I.mass * t * B.length S)

def add (P : Operation K D s χ) : Book α χ where
  Index := B.Index ⊕ α × P.cells
  entry := Sum.elim B.entry (fun z => (z.1,z.2))

theorem add_family (P : Operation K D s χ) :
    (B.add P).family S w he = P.additional S w he (B.family S w he) := by
  funext i
  cases i <;> rfl

theorem length_add (P : Operation K D s χ) :
    (B.add P).length S = B.length S + Fintype.card α * S.amount P.cells := by
  change (∑ i : B.Index ⊕ (α × P.cells),
    (S.band ((Sum.elim B.entry (fun z : α × P.cells => (z.1,(z.2 : χ))) i).2)).len) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (∑ z : P.cells, (S.band z).len) = S.amount P.cells :=
    Finset.sum_attach P.cells (fun z => (S.band z).len)
  rw [h]
  rfl

theorem capacity_add (P : Operation K D s χ) (I : Sector) (t : ℝ) :
    (B.add P).capacity S b I t =
      B.capacity S b I t + Implementation.chargeCells P S α b I t := by
  rw [capacity, length_add, capacity, Implementation.chargeCells]
  ring

def run : Steps K D s χ → Book α χ → Book α χ
  | [], B => B
  | P :: L, B => run L (B.add P)

theorem run_append (L R : Steps K D s χ) :
    run (L ++ R) B = run R (run L B) := by
  induction L generalizing B with
  | nil => rfl
  | cons _ _ ih => exact ih _

def Before (L : Steps K D s χ) :=
  ∀ i, ∀ P ∈ L, ∀ z ∈ P.cells, S.pos z < S.pos (B.spot i)

theorem before_tail (h : B.Before S (P :: L)) (hp : ∀ Q ∈ L, S.before P Q) :
    (B.add P).Before S L := by
  rintro (i|⟨_,z⟩) Q hQ y hy
  · exact h i Q (List.mem_cons_of_mem _ hQ) y hy
  · exact hp Q hQ z z.property y hy

def Has (a : α) (x : χ) := ∃ i, B.entry i = (a,x)

theorem has_add (a : α) (x : χ) :
    (B.add P).Has a x ↔ B.Has a x ∨ x ∈ P.cells := by
  constructor
  · rintro ⟨i|⟨a',z⟩,h⟩
    · exact Or.inl ⟨i,h⟩
    · change (a',z.val) = (a,x) at h
      rw [← show z.val = x from congrArg Prod.snd h]
      exact Or.inr z.property
  · rintro (⟨i,hi⟩|hx)
    · exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr (a,⟨x,hx⟩),rfl⟩

theorem has_run (L : Steps K D s χ) (a : α) (x : χ) :
    (run L B).Has a x ↔ B.Has a x ∨ ∃ P ∈ L, x ∈ P.cells := by
  induction L generalizing B with
  | nil => simp [run]
  | cons P L ih =>
    rw [run,ih,has_add,or_assoc]
    simp only [List.mem_cons]
    grind

#print axioms capacity_add
#print axioms has_run
end Book
end ErdosWoods.Comparison.Orders.Tree
