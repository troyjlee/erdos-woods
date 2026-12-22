import SpectralCrossCost

/-!
# Exact quadratic accounting for a scalar sink

Intermediate terms cancel. The remaining sum involves only the
directed differences of orders, with no symmetry assumption on
the matrix representing the archimedean form.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X ι : Type} [Field E] [Fintype X] [Fintype ι] {K d : ℕ}

namespace Cost
variable (c : X → X → ℝ)

variable (T : Trail X ι K d)

theorem sink_sum (n : ℕ) :
    tally T.input (form c) + (∑ k ∈ range n, tally (T.packet k) (form c)) =
    (∑ k ∈ range n, tally (T.residue k) (form c)) + tally (T.held n) (form c) +
      ∑ k ∈ range n, price c (T.held k) (T.packet k) := by
  induction n with
  | zero => simp [Trail.held,follow]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ← add_assoc, ih]
    have he : tally (T.held n) (form c) + tally (T.packet n) (form c) =
        tally (T.held (n+1)) (form c) + tally (T.residue n) (form c) +
          price c (T.held n) (T.packet n) := compare c _ _
    linear_combination he

omit [Fintype X] [Fintype ι] in
theorem gap_eq (n : ℕ) (i : ι) (x y : X) :
    gap (fun x => T.held n x i) (fun x => T.packet n x i) x y = T.miss n x y i := by
  unfold gap Trail.miss Trail.decrement
  rw [T.held_succ]
  congr 1
  dsimp only
  omega

def amount (x y : X) (i : ι) := ∑ k ∈ range (2*K), T.miss k x y i

theorem price_sum :
    (∑ k ∈ range (2*K), price c (T.held k) (T.packet k)) =
    ∑ i, ∑ x, ∑ y, (c x y + c y x) * (amount T x y i : ℝ) := by
  unfold price loss
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [gap_eq,amount,mul_sum]

variable (E) in
theorem sink_form :
    tally T.input (form c) + (sink E T.input T.packet (2*K)).inputs (form c) =
    (sink E T.input T.packet (2*K)).outputs (form c) +
      ∑ i, ∑ x, ∑ y, (c x y + c y x) * (amount T x y i : ℝ) := by
  rw [sink_inputs,sink_outputs,← price_sum]
  exact sink_sum _ _ _

#print axioms sink_form
end Cost
end ErdosWoods.Comparison.Orders.Filtration
