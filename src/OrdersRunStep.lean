import OrdersSchedule

/-!
# Visiting all residue sites on one leaf

The input alphabets have just one residue coordinate at each step.
The running value agrees, after any prefix of a visit order, with the
simultaneous digit formula on that prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

variable {v : FinPlace K} {D : ℕ} {s : Shape}
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

variable {χ : Type} {ε δ : ℝ}

open Schedule
namespace Sites
variable (S : Sites K p ι)
  (hp : p.Coprime D) (j : s.Leaf) (cell : ι → χ)

def insertStep (A : Finset ι) (i : ι) : Operation K D s χ where
  place := S.place i
  reg l := if l = j then S.entry β hp i (first A) else Register.idle
  cells := {cell i}

def visits (A : Finset ι) : List ι → Steps K D s χ
  | [] => []
  | i :: l => S.insertStep β hp j cell A i :: visits (insert i A) l

def Running (A : Finset ι) (x y : Value K s) :=
  (∀ l, l ≠ j → y l = x l) ∧ ∃ u, y j = S.stage β A (x j) u

theorem begin_run (x : Value K s) : S.Running β j ∅ x x :=
  ⟨fun _ _ => rfl,0,by simp [stage]⟩

variable {x y : Value K s} {A : Finset ι} {i : ι}

theorem arrive (hi : i ∉ A) (hy : S.Running β j A x y) :
    (S.insertStep β hp j cell A i).ready y := by
  intro l
  by_cases h : l = j
  · subst l
    obtain ⟨u,hu⟩ := hy.2
    simp only [insertStep,↓reduceIte,hu]
    exact S.usable_stage β hp i A hi _ u
  simp [insertStep,h,Register.idle]

theorem insert_value (z : (S.insertStep β hp j cell A i).Input) :
    ∃ w : Res (S.place i), (S.insertStep β hp j cell A i).update y z j =
      (S.entry β hp i (first A)).store (y j) w := by
  have e : (S.insertStep β hp j cell A i).reg j = S.entry β hp i (first A) := ite_eq_left rfl
  suffices h : ∀ u, ∃ w : Res (S.place i),
      ((S.insertStep β hp j cell A i).reg j).store (y j) u =
        (S.entry β hp i (first A)).store (y j) w from h (z j)
  rw [e]
  exact fun u => ⟨u,rfl⟩

theorem pass (hi : i ∉ A) (hy : S.Running β j A x y)
    (z : (S.insertStep β hp j cell A i).Input) :
    S.Running β j (insert i A) x ((S.insertStep β hp j cell A i).update y z) := by
  constructor
  · intro l h
    have e : (S.insertStep β hp j cell A i).reg l = Register.idle := ite_eq_right h
    have hh : ∀ u, ((S.insertStep β hp j cell A i).reg l).store (y l) u = y l := by
      rw [e]
      exact Register.store_idle _
    exact (hh (z l)).trans (hy.1 l h)
  obtain ⟨u,hu⟩ := hy.2
  obtain ⟨w,hw⟩ := S.insert_value β hp j cell (y:=y) z
  let a := Function.update u i w
  have hu' : S.stage β A (x j) u = S.stage β A (x j) a := by
    have hh : S.group β A u = S.group β A a := by
      unfold group
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := by rintro rfl; exact hi hk
      rw [show a k = u k from Function.update_of_ne hki _ _]
    rw [stage,stage,hh]
  refine ⟨a,hw.trans ?_⟩
  rw [hu,hu',←S.entry_stage β hp i A hi _ a]
  exact congrArg _ (Function.update_self i w u).symm

theorem traverse {l : List ι} (hl : l.Nodup) (ha : ∀ i ∈ l, i ∉ A)
    (hy : S.Running β j A x y) :
    Executes (S.visits β hp j cell A l) y (S.Running β j (A ∪ l.toFinset) x) := by
  induction l generalizing A y with
  | nil =>
    rw [List.toFinset_nil,Finset.union_empty]
    exact hy
  | cons i l ih =>
    have hi := ha i (by simp)
    obtain ⟨hn,h⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.union_insert,← Finset.insert_union]
    refine ⟨S.arrive β hp j cell hi hy,fun z => ih h ?_ (S.pass β hp j cell hi hy z)⟩
    intro k hk
    simp only [Finset.mem_insert]
    exact fun he => he.elim (fun e => hn (e ▸ hk)) (ha k (List.mem_cons_of_mem _ hk))

#print axioms traverse
end Sites
end ErdosWoods.Comparison.Orders.Tree
