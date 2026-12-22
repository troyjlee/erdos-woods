import SpectralDrain

/-!
# Scalar supply by two comparisons and two scalar sinks

The three distinguished packets give the minimum of their three
orders. Both excess profiles are fed to independent sinks, so the
only scalar residues are the outputs of these two sinks.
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
variable (a b z : X → ι → ℕ)
  (G : Recipe (packets E (large a b)) (blank E X))
  (H : Recipe (packets E (large (small a b) z)) (blank E X))
  (c : (X → ℕ) → ℝ)

def through : Recipe (packets E a) (packets E (small a b)) :=
  Recipe.ofProcess (pass a b G.process)

def source : Recipe (blank E X) (packets E (small (small a b) z)) :=
  ((Recipe.ofProcess (Process.fresh E a)).serial (through a b G)).serial
    (through (small a b) z H)

theorem through_inputs : (through a b G).inputs c = tally b c + G.inputs c := tally_join _ _ _
theorem through_outputs : (through a b G).outputs c = G.outputs c := rfl

theorem source_inputs : (source a b z G H).inputs c =
    (tally a c + (tally b c + G.inputs c)) + (tally z c + H.inputs c) := by
  simp [source,through_inputs]

theorem source_outputs : (source a b z G H).outputs c = G.outputs c + H.outputs c := by
  simp [source,through_outputs]

theorem through_bound {d : ℝ} (h : G.Bounded w d) :
    (through a b G).Bounded w (2*d) := pass_bound w a b h

theorem source_bound {p u : ℝ} (hG : G.Bounded w p) (hH : H.Bounded w u) :
    (source a b z G H).Bounded w ((2*p)*(2*u)) := by
  have hf : (Recipe.ofProcess (Process.fresh E a)).Bounded w 1 := Process.fresh_bound _ _
  have ha := hf.serial (through_bound a b G hG)
  rw [one_mul] at ha
  exact ha.serial (through_bound _ _ H hH)

theorem simple_bound (f g : ℕ → X → ι → ℕ) (n : ℕ) (w : AbsoluteValue E ℝ) :
    (source a b z (sink E _ f n) (sink E _ g n)).Bounded w ((2^(n+1))^2) := by
  rw [pow_two,pow_succ']
  exact source_bound _ _ _ _ _ (sink_bound _ _ _ w) (sink_bound _ _ _ w)

#print axioms simple_bound
#print axioms source_outputs
end Comparator
end ErdosWoods.Comparison.Orders.Filtration
