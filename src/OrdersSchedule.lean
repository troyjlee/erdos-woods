import OrdersCompletion

/-!
# Finite schedules of simultaneous register extensions

The execution condition quantifies over every possible assignment to
the independent digits. This allows concatenation without choosing or
classifying the earlier representation of a raw coordinate.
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

abbrev Value (K : Type) [Field K] [NumberField K] (s : Shape) := s.Leaf → 𝓞 K

structure Operation (K : Type) [Field K] [NumberField K] (D : ℕ) (s : Shape) (χ : Type) where
  place : FinPlace K
  reg : s.Leaf → Register place D
  cells : Finset χ

namespace Operation
variable (P : Operation K D s χ)

abbrev Input := (j : s.Leaf) → (P.reg j).Digit

def update (x : Value K s) (z : P.Input) : Value K s :=
  fun j => (P.reg j).store (x j) (z j)

def ready (x : Value K s) := ∀ j, (P.reg j).usable (x j)

def factor (j : s.Leaf) := (P.reg j).factor
def length (j : s.Leaf) := (P.reg j).length

theorem permits {m n : ℕ} (h : m ∣ D^n) :
    Output.Permits (∏ j, (P.factor j:𝓞 K)) m := by
  have hf : Nat.Coprime (∏ j, P.factor j) D :=
    Nat.coprime_prod_left_iff.mpr fun j _ => (P.reg j).safe
  rw [← Nat.cast_prod]
  exact ⟨Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (P.reg j).pos).ne',
    Or.inr ((hf.pow_right n).of_dvd_right h).cast⟩

end Operation

namespace Schedule
abbrev Steps (K : Type) [Field K] [NumberField K] (D : ℕ) (s : Shape) (χ : Type) :=
  List (Operation K D s χ)
variable {L R : Steps K D s χ} {x : Value K s} {f g : Value K s → Prop}

def Executes : Steps K D s χ → Value K s → (Value K s → Prop) → Prop
  | [], x, f => f x
  | P :: L, x, f => P.ready x ∧ ∀ z, Executes L (P.update x z) f

theorem Executes.mono (h : Executes L x f) (hf : ∀ y, f y → g y) :
    Executes L x g := by
  induction L generalizing x with
  | nil => exact hf _ h
  | cons P L ih => exact ⟨h.1,fun z => ih (h.2 z)⟩

theorem Executes.append (h : Executes L x f) (hr : ∀ y, f y → Executes R y g) :
    Executes (L ++ R) x g := by
  induction L generalizing x with
  | nil => exact hr _ h
  | cons P L ih => exact ⟨h.1,fun z => ih (h.2 z)⟩

def factor (L : Steps K D s χ) (j : s.Leaf) := (L.map fun P => P.factor j).prod

def length (L : Steps K D s χ) (j : s.Leaf) := (L.map fun P => P.length j).sum

def Stable (β : Basis d ℤ (𝓞 K)) (L : Steps K D s χ) :=
  ∀ x, Executes L x (fun y => ∀ j, Drift β (factor L j) (x j) (y j))

variable {β}

@[simp] theorem factor_append (L R : Steps K D s χ) (j) :
    factor (L ++ R) j = factor L j * factor R j := by simp [factor]

@[simp] theorem length_append (L R : Steps K D s χ) (j) :
    length (L ++ R) j = length L j + length R j := by simp [length]

theorem Stable.append (h : Stable β L) (hr : Stable β R) : Stable β (L ++ R) := by
  intro x
  refine (h x).append fun y hy => (hr y).mono fun z hz j => ?_
  rw [factor_append,mul_comm]
  exact (hy j).trans (hz j)

theorem stable_nil : Stable β ([] : Steps K D s χ) := fun x j => Drift.one β (x j)

theorem Stable.flatMap {α : Type} (w : α → Steps K D s χ)
    (l : List α) (h : ∀ i ∈ l, Stable β (w i)) : Stable β (l.flatMap w) := by
  induction l with
  | nil => exact stable_nil
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact (h i (by simp)).append (ih fun j hj => h j (by simp [hj]))

#print axioms Stable.flatMap
end Schedule
end ErdosWoods.Comparison.Orders.Tree
