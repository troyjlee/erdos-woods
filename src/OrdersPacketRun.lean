import OrdersOperationPrice
import OrdersLevelEffect

/-!
# Running the schedule on raw packets

The base projection forgets only independent fresh digit coordinates.
The same bounded-drift law holds on every coordinate of every packet.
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

structure Source (K b : Type) [Field K] [NumberField K] (q : Direction η s I) where
  X : Type
  [finite : Finite X]
  [present : Nonempty X]
  env : Env X
  signal : Raw K b env q

attribute [instance] Source.finite Source.present

namespace Source
variable (x : Source K b q)

def col (i : b) (z : x.X) : Value K s := fun j => x.signal.val j i z

def extend (P : Operation K D s χ) : Source K b q where
  X := x.X × P.Letters b
  env := x.env.prod (P.env b q)
  signal := P.extend x.signal

def run : Steps K D s χ → Source K b q → Source K b q
  | [], x => x
  | P :: L, x => run L (x.extend P)

theorem run_append (L R : Steps K D s χ) :
    run (L ++ R) x = run R (run L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

def project : (L : Steps K D s χ) → (x : Source K b q) → (run L x).X → x.X
  | [], _ => id
  | P :: L, x => Prod.fst ∘ project L (x.extend P)

theorem project_local (L : Steps K D s χ) :
    (run L x).env.Local x.env (project L x) := by
  induction L generalizing x with
  | nil => exact Env.local_id
  | cons P L ih => exact (Env.local_fst (B:=P.env b q)).comp (ih (x.extend P))

def Feeds (L : Steps K D s χ) := ∀ i z, Executes L (x.col i z) (fun _ => True)

omit [Fintype b] in
theorem feeds (h : Stable β L) : x.Feeds L :=
  fun _ _ => (h _).mono (fun _ _ => trivial)

omit [Fintype b] in
theorem feeds_head (h : x.Feeds (P::L)) : P.enabled x.signal :=
  fun j i z => (h i z).1 j

theorem feeds_tail (h : x.Feeds (P::L)) : (x.extend P).Feeds L :=
  fun i z => (h i z.1).2 (fun j => z.2 j i)

theorem realize (i : b) (z : (run L x).X) {f : Value K s → Prop}
    (h : Executes L (x.col i (project L x z)) f) : f ((run L x).col i z) := by
  induction L generalizing x with
  | nil => exact h
  | cons P L ih =>
    let u := project L (x.extend P) z
    exact ih (x.extend P) z (h.2 (fun j => u.2 j i))

theorem drift (h : Stable β L) (j : s.Leaf) (i : b) (z : (run L x).X) :
    Drift β (factor L j) (x.signal.val j i (project L x z)) ((run L x).signal.val j i z) :=
  x.realize i z (h _) j

/-- The full forgotten factor of the alphabet can also be realized as
one finite product. -/
theorem independent (L : Steps K D s χ) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (e : (run L x).X ≃ x.X × Y),
      ∀ z, (e z).1 = project L x z := by
  induction L generalizing x with
  | nil => exact ⟨Unit,inferInstance,inferInstance,(Equiv.prodPUnit x.X).symm,fun _ => rfl⟩
  | cons P L ih =>
    obtain ⟨Y,_,_,e,he⟩ := ih (x.extend P)
    exact ⟨P.Letters b × Y,inferInstance,inferInstance,
      e.trans (Equiv.prodAssoc x.X (P.Letters b) Y),fun z => congrArg Prod.fst (he z)⟩

#print axioms drift
#print axioms independent
end Source
end ErdosWoods.Comparison.Orders.Tree
