import OrdersRunStep

/-!
# Multipliers and total capacity of a run in any visiting order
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

open Finset

theorem visits_factor (l : List ι) (A : Finset ι) (j' : s.Leaf) :
    factor (S.visits β hp j cell A l) j' =
      if j' = j ∧ A = ∅ ∧ l ≠ [] then p else 1 := by
  induction l generalizing A with
  | nil => simp [visits,factor]
  | cons i l ih =>
    rw [visits,show ∀ (x : Operation K D s χ) L, factor (x::L) j' =
      x.factor j' * factor L j' from fun _ _ => rfl,ih]
    by_cases h : j' = j
    · subst j'
      simp [Operation.factor,insertStep,entry,stride,first]
    · simp [Operation.factor,insertStep,h,Register.idle]

theorem visits_length (l : List ι) (A : Finset ι) (j' : s.Leaf) :
    Schedule.length (S.visits β hp j cell A l) j' =
      if j' = j then (l.map S.length).sum else 0 := by
  induction l generalizing A with
  | nil => simp [visits,Schedule.length]
  | cons i l ih =>
    rw [visits,show ∀ (x : Operation K D s χ) L, Schedule.length (x::L) j' =
      x.length j' + Schedule.length L j' from fun _ _ => rfl,ih]
    by_cases h : j' = j
    · simp [Operation.length,insertStep,h,S.entry_length]
    · simp [Operation.length,insertStep,h]

theorem visits_stable (h : p.Prime) [Nonempty ι] {l : List ι}
    (hl : l.Nodup) (hs : l.toFinset = univ) : Stable β (S.visits β hp j cell ∅ l) := by
  intro x
  have hne : l ≠ [] := by
    intro he
    apply (univ_nonempty (α:=ι)).ne_empty
    rw [←hs,he,List.toFinset_nil]
  have e := S.traverse β hp j cell hl (A:=∅) (by simp) (S.begin_run β j x)
  rw [empty_union,hs] at e
  refine e.mono fun y hy j' => ?_
  rw [visits_factor]
  by_cases he : j' = j
  · subst j'
    obtain ⟨w,hw⟩ := hy.2
    rw [ite_eq_left ⟨rfl,rfl,hne⟩,hw]
    exact S.drift β h univ_nonempty _ _
  · rw [ite_eq_right (by simp [he]),hy.1 j' he]
    exact Drift.one _ _

theorem visits_map (l : List ι) (A : Finset ι) :
    (S.visits β hp j cell A l).map Operation.cells = l.map (fun i => {cell i}) := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => rw [visits,List.map_cons,List.map_cons,ih];rfl

theorem visits_mem {l : List ι} {A : Finset ι} {P : Operation K D s χ}
    (h : P ∈ S.visits β hp j cell A l) :
    ∃ i ∈ l, ∃ B, P = S.insertStep β hp j cell B i := by
  induction l generalizing A with
  | nil => simp [visits] at h
  | cons i l ih =>
    rw [visits,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨i,List.mem_cons_self ..,A,h⟩
    obtain ⟨a,ha,H⟩ := ih h
    exact ⟨a,List.mem_cons_of_mem _ ha,H⟩

#print axioms visits_stable
end Sites
end ErdosWoods.Comparison.Orders.Tree
