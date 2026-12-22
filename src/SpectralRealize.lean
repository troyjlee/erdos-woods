import SpectralRequested

/-!
# Concrete packet realizations for a pair of order envelopes

A single shift of all profiles is built into the specification.
The source and sink have the same selected orders and can use different
packet families in a larger construction.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Recipe
variable [Fintype ι] {a b : X → ι → ℕ} {κ : Type} [Fintype κ] {A : Scene E X κ}

def output_eq (F : Recipe A (packets E a)) (h : a = b) : Recipe A (packets E b) := h ▸ F

omit [Fintype ι] in
@[simp] theorem input_eq_values (F : Recipe A (packets E a)) (h : a = b) (c : (X → ℕ) → ℝ) :
    (F.output_eq h).inputs c = F.inputs c := by subst b; rfl

omit [Fintype ι] in
@[simp] theorem output_eq_values (F : Recipe A (packets E a)) (h : a = b) (c : (X → ℕ) → ℝ) :
    (F.output_eq h).outputs c = F.outputs c := by subst b; rfl

theorem bound_eq (F : Recipe A (packets E a)) (h : a = b) {w : AbsoluteValue E ℝ} {d : ℝ}
    (hb : F.Bounded w d) : (F.output_eq h).Bounded w d := by subst b; exact hb
end Recipe

namespace Extension.Request
variable [Fintype ι] {P : Extension X Y ι K d Z} (R : P.Request)

def produce (E : Type) [Field E] : Recipe (blank E X) (packets E R.wanted) :=
  (source (full (P:=P)) R.high R.marked
    (sink E _ R.first.trail.packet (2*K))
    (sink E _ R.second.trail.packet (2*K))).output_eq R.small_second

def absorb (E : Type) [Field E] : Recipe (packets E R.wanted) (blank E X) :=
  sink E _ R.main.trail.packet (2*K)

theorem produce_bound (w : AbsoluteValue E ℝ) :
    (R.produce E).Bounded w ((2^(2*K+1))^2) :=
  Recipe.bound_eq _ _ (simple_bound _ _ _ _ _ _ w)

theorem absorb_bound (w : AbsoluteValue E ℝ) :
    (R.absorb E).Bounded w (2^(2*K)) := sink_bound _ _ _ w

variable (E) (c : (X → ℕ) → ℝ)
theorem produce_inputs :
    (R.produce E).inputs c =
      (tally (full (P:=P)) c + (tally R.high c +
        ∑ k ∈ range (2*K), tally (R.first.trail.packet k) c)) +
        (tally R.marked c + ∑ k ∈ range (2*K), tally (R.second.trail.packet k) c) := by
  erw [produce,Recipe.input_eq_values,source_inputs,sink_inputs,sink_inputs]

theorem produce_outputs :
    (R.produce E).outputs c =
      (sink E R.first.trail.input R.first.trail.packet (2*K)).outputs c +
        (sink E R.second.trail.input R.second.trail.packet (2*K)).outputs c := by
  erw [produce,Recipe.output_eq_values,source_outputs,sink_outputs,sink_outputs,
    sink_outputs,sink_outputs,R.large_first]
  rw [show small (full (P:=P)) R.high = R.coreLine from rfl,R.large_second]

#print axioms produce_bound
#print axioms produce_inputs
#print axioms produce_outputs
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
