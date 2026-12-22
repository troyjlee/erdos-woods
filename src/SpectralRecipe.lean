import SpectralExchangeCost

/-!
# Recording the exact input and output profiles of a construction

The order sum accepts any real functional on a single profile.
This includes the arithmetic weight, the archimedean quadratic
form and the residual energy. The indices are retained so that
each input can subsequently be assigned its own leaves.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {A : Scene E X ι} {B : Scene E X κ} {C : Scene E X ν} {D : Scene E X μ}
variable {I J K H : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H]
  {q : X → I → ℕ} {r : X → J → ℕ} {s : X → K → ℕ} {t : X → H → ℕ}
variable {w : AbsoluteValue E ℝ} {d b : ℝ}
open Finset

def tally (q : X → I → ℕ) (c : (X → ℕ) → ℝ) :=
  ∑ i, c fun x => q x i

@[simp] theorem tally_void (c : (X → ℕ) → ℝ) : tally (voidOrder X) c = 0 := by simp [tally]

@[simp] theorem tally_join (q : X → I → ℕ) (r : X → J → ℕ) (c : (X → ℕ) → ℝ) :
    tally (join q r) c = tally q c + tally r c := by
  simp [tally,Fintype.sum_sum_type,join]

structure Recipe (A : Scene E X ι) (B : Scene E X κ) where
  In : Type
  Out : Type
  [fi : Fintype In]
  [fo : Fintype Out]
  input : X → In → ℕ
  output : X → Out → ℕ
  process : Process A B input output

attribute [instance] Recipe.fi Recipe.fo

namespace Recipe

def ofProcess (F : Process A B q r) : Recipe A B where
  In := I
  Out := J
  input := q
  output := r
  process := F

def serial (F : Recipe A B) (G : Recipe B C) : Recipe A C :=
  ofProcess (F.process.serial G.process)

def inputs (F : Recipe A B) (c : (X → ℕ) → ℝ) := tally F.input c
def outputs (F : Recipe A B) (c : (X → ℕ) → ℝ) := tally F.output c
def Bounded (F : Recipe A B) (w : AbsoluteValue E ℝ) (d : ℝ) := F.process.Bounded w d

@[simp] theorem inputs_serial (F : Recipe A B) (G : Recipe B C) (c : (X → ℕ) → ℝ) :
    (F.serial G).inputs c = F.inputs c + G.inputs c := tally_join _ _ _

@[simp] theorem outputs_serial (F : Recipe A B) (G : Recipe B C) (c : (X → ℕ) → ℝ) :
    (F.serial G).outputs c = F.outputs c + G.outputs c := by
  rw [add_comm]
  exact tally_join _ _ _

theorem Bounded.serial {F : Recipe A B} {G : Recipe B C} (h : F.Bounded w d) (g : G.Bounded w b) :
    (F.serial G).Bounded w (d*b) := Process.Bounded.serial h g

omit [Fintype κ] in
@[simp] theorem inputs_ofProcess (F : Process A B q r) (c : (X → ℕ) → ℝ) :
    (ofProcess F).inputs c = tally q c := rfl

omit [Fintype κ] in
@[simp] theorem outputs_ofProcess (F : Process A B q r) (c : (X → ℕ) → ℝ) :
    (ofProcess F).outputs c = tally r c := rfl

end Recipe
end ErdosWoods.Comparison.Orders.Filtration
