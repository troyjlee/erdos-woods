import OrdersFieldTree
import OrdersWindows
import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Beal.Degree.Segre

/-!
# Applying the actual finite-field theorem of the Beal release

The fresh-input hypothesis in the node recurrence follows from the
Segre estimate for the same price system that is used in the comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

open NumberField OAI.NumberTheory.Transcendence.Arith
namespace Batch
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {η H : ℝ} {s : Shape}

theorem convolution (P : WindowPrice.System K) (Z : ScaledModel v 0)
    (hZ : Z.testPrice.SameTaps P.C)
    (pitch : Pitch η) (k d : ℕ) (q : Direction η s I) (h : s.height ≤ d)
    (ht : 0 ≤ t) (hT : 3^d*t ≤ H) :
    0 ≤ (raw Z.series F H k d q h).deficit t ∧
    (raw Z.series F H k d q h).deficit t ≤
    Asymptotic.const Z.U (allowance d η t I.mass (Nat.card F) (size k d)) := by
  have := Cone.costs
  have := bose
  have := profiles
  have := Degree.segreTheory
  exact ⟨deficit_nonneg _ ht,raw_deficit (Segre.saturated P Z hZ) pitch k d q h ht hT⟩

#print axioms convolution
end Batch
end ErdosWoods.Comparison.Orders.Tree
