import SpectralComparator
import SpectralSink

/-!
# A simultaneous filtered comparison of scalar lines

One packet family enters the continuing lines, taking the smaller
order at each slot. All larger orders can be left as residual lines
or absorbed through a second graded process.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Comparator
open Finset Matrix
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι X : Type} [Fintype ι] (q f : ι → ℕ)

variable (a b : X → ι → ℕ)

def small (x : X) := lo (a x) (b x)
def large (x : X) := hi (a x) (b x)

variable (E) in
def move : Move ((packets E a).pair (packets E b))
    ((packets E (small a b)).pair (packets E (large a b))) (side false) where
  L := fromBlocks 1 (-1) 0 1
  T x := compare E (a x) (b x)
  regular x := (unit E _ _).regular
  leading x := by
    let P := mask E (a x) (b x)
    let I := (1 : Matrix ι ι E)
    change ∀ i j, ¬side false i j →
      (fromBlocks I I (-P) (I-P) * fromBlocks I 0 0 I *
        fromBlocks I (-I) 0 I) i j = (fromBlocks I 0 0 I) i j
    unfold I
    rw [fromBlocks_one,Matrix.mul_one,fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.mul_zero,
      Matrix.mul_neg,neg_neg,add_zero,neg_add_cancel,add_sub_cancel]
    rintro (i|i) (j|j) h <;> simp [side,Matrix.one_apply] at h ⊢

variable (E) in
theorem unit_move : (move E a b).UnitVolume := fun _ => unit E _ _

variable (E) in
def keep : Process (packets E a) (packets E (small a b)) b (large a b) where
  grade := fun _ => 1
  move := (move E a b).weaken (by
    rintro (i|i) (j|j) h <;> simp [side,prior,position] at h ⊢)
  unit := (unit_move E a b).weaken _

variable {I J : Type} [Fintype I] [Fintype J] {s : X → I → ℕ} {t : X → J → ℕ}

def pass (G : Process (packets E (large a b)) (blank E X) s t) :
    Process (packets E a) (packets E (small a b)) (join b s) t := by
  let M := Process.finish (move E a b) G (unit_move E a b)
  exact ⟨M.grade, M.move.rename (names_pack_assoc _ _ _) (Scene.names_self _) (fun _ _ => id),
    M.unit.rename _ _ _⟩

#print axioms keep
#print axioms pass
end ErdosWoods.Comparison.Orders.Filtration.Comparator
