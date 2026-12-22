import OrdersRunEffect

/-!
# Drift control at every initial segment of a residue run

One partial run uses a restricted residue tuple. The same delay estimate as
for a full tuple therefore applies even while a rational prime is in use.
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


namespace Schedule

def Safe (β : Module.Basis r ℤ (𝓞 K)) (L : Steps K D s χ) :=
  ∀ i, Stable β (L.take i)

theorem Safe.of_prefix (h : Safe β L) (hp : R <+: L) : Stable β R := by
  rw [List.prefix_iff_eq_take.mp hp]
  exact h _

theorem Safe.append (h : Safe β L) (g : Safe β R) : Safe β (L ++ R) := by
  intro i
  rw [List.take_append]
  exact (h _).append (g _)

theorem Safe.single (h : Stable β [P]) : Safe β [P] := by
  rintro (_ | i)
  · exact stable_nil
  · simpa using h

theorem Safe.flatMap {ι : Type} (w : ι → Steps K D s χ) (l : List ι)
    (h : ∀ i ∈ l, Safe β (w i)) : Safe β (l.flatMap w) := by
  induction l with
  | nil => intro i; simp only [List.flatMap_nil,List.take_nil]; exact stable_nil
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact (h i (by simp)).append (ih fun j hj => h j (by simp [hj]))

theorem factor_pos (L : Steps K D s χ) (j) : 0 < factor L j := by
  induction L with
  | nil => exact Nat.one_pos
  | cons P L ih => exact Nat.mul_pos (P.reg j).pos ih

theorem factor_le (hp : L <+: R) (j) : factor L j ≤ factor R j := by
  obtain ⟨u,rfl⟩ := hp
  rw [factor_append]
  exact Nat.le_mul_of_pos_right _ (factor_pos u j)
end Schedule

namespace Sites
variable {p : ℕ} {ι : Type} [Fintype ι]
  (S : Sites K p ι) (β : Module.Basis r ℤ (𝓞 K))
  (hp : p.Coprime D) (j : s.Leaf) (cell : ι → χ)

open Finset

theorem visits_take (A : Finset ι) (l : List ι) (n : ℕ) :
    (S.visits β hp j cell A l).take n = S.visits β hp j cell A (l.take n) := by
  induction l generalizing A n with
  | nil => simp [visits]
  | cons i l ih =>
    cases n
    · rfl
    · simp only [visits,List.take_succ_cons,ih]

theorem visits_stable_partial (h : p.Prime) {l : List ι}
    (hl : l.Nodup) : Stable β (S.visits β hp j cell ∅ l) := by
  by_cases hne : l = []
  · subst l; exact stable_nil
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hne
  intro x
  have e := S.traverse β hp j cell hl (A:=∅) (by simp) (S.begin_run β j x)
  rw [empty_union] at e
  refine e.mono fun y hy j' => ?_
  rw [visits_factor]
  by_cases he : j' = j
  · subst j'
    obtain ⟨w,hw⟩ := hy.2
    rw [ite_eq_left ⟨rfl,rfl,hne⟩,hw]
    exact S.drift β h ⟨i,List.mem_toFinset.mpr hi⟩ _ _
  · rw [ite_eq_right (by simp [he]),hy.1 j' he]
    exact Drift.one _ _

theorem visits_safe (h : p.Prime) {l : List ι} (hl : l.Nodup) :
    Safe β (S.visits β hp j cell ∅ l) := by
  intro i
  rw [visits_take]
  exact S.visits_stable_partial β hp j cell h (hl.sublist (List.take_prefix i l).sublist)

#print axioms visits_safe
end Sites
end ErdosWoods.Comparison.Orders.Tree
