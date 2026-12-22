import SpectralRecipe

/-!
# A scalar sink of arbitrary finite length

At each step the continuing order is the minimum. Each displaced
maximum becomes a scalar residual. At the end the last minimum can
also be discharged. The bound is uniform in the number of simultaneous
lines and in the length of the frequency grid.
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

namespace Comparator
variable (a : X → ι → ℕ) (f : ℕ → X → ι → ℕ) (n : ℕ) (c : (X → ℕ) → ℝ)

def follow : ℕ → X → ι → ℕ
  | 0 => a
  | n+1 => small (follow n) (f n)

def leave (n : ℕ) := large (follow a f n) (f n)

variable (E) in
def steps : (n : ℕ) → Recipe (packets E a) (packets E (follow a f n))
  | 0 => Recipe.ofProcess (Process.idle (packets E a))
  | n+1 => (steps n).serial (Recipe.ofProcess (keep E (follow a f n) (f n)))

variable (E) in
def sink : Recipe (packets E a) (blank E X) :=
  (steps E a f n).serial (Recipe.ofProcess (Process.residual E (follow a f n)))

variable (E) in
theorem steps_inputs : (steps E a f n).inputs c = ∑ k ∈ range n, tally (f k) c := by
  induction n with
  | zero => rw [steps,sum_range_zero]; exact tally_void c
  | succ n ih => rw [steps,Recipe.inputs_serial,ih,sum_range_succ]; rfl

variable (E) in
theorem steps_outputs : (steps E a f n).outputs c = ∑ k ∈ range n, tally (leave a f k) c := by
  induction n with
  | zero => rw [steps,sum_range_zero]; exact tally_void c
  | succ n ih =>
    rw [steps,Recipe.outputs_serial,ih,sum_range_succ]
    rfl

theorem steps_bound (w : AbsoluteValue E ℝ) : (steps E a f n).Bounded w (2^n) := by
  induction n with
  | zero =>
    rw [steps,pow_zero]
    exact Move.bounded_identity _ _
  | succ n ih =>
    rw [steps,pow_succ]
    exact ih.serial (keep_bound _ _ _)

variable (E) in
theorem sink_inputs : (sink E a f n).inputs c = ∑ k ∈ range n, tally (f k) c := by
  simp [sink,steps_inputs]

variable (E) in
theorem sink_outputs : (sink E a f n).outputs c =
    (∑ k ∈ range n, tally (leave a f k) c) + tally (follow a f n) c := by
  simp [sink,steps_outputs]

theorem sink_bound (w : AbsoluteValue E ℝ) : (sink E a f n).Bounded w (2^n) := by
  unfold sink
  exact (mul_one (2^n:ℝ)) ▸ (steps_bound a f n w).serial
    (G:=Recipe.ofProcess (Process.residual E (follow a f n))) (Process.residual_bound _ _)

#print axioms sink_bound
#print axioms sink_outputs
end Comparator
end ErdosWoods.Comparison.Orders.Filtration
