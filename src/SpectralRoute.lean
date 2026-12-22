import SpectralSink
import SpectralGraph

/-!
# Supply and absorption around an exchange

A source and a sink may use their own packets. The selected space
keeps precisely the indicated orders. All remaining orders leave
through the scalar outputs of the two constructions.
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
  {d : Bool}

def Process.around (F : Process (blank E X) B q r)
    (Q : Move (A.pair B) (C.pair D) (side d)) (hQ : Q.UnitVolume)
    (G : Process D (blank E X) s t) :
    Process A C (join (join (voidOrder X) q) s) (join t (join (voidOrder X) r)) :=
  (Process.append A F).serial (Process.finish Q G hQ)

namespace Exchange
variable (A : Scene E X ι) (w : X → ι → ℕ) (S : Set X) (B : Matrix ι ι E)

def next : Scene E X ι where
  order x := if x ∈ S then w x else A.order x
  rows := A.rows

def displaced (x : X) := if x ∈ S then A.order x else w x

omit [Fintype ι] in
theorem split_result : (result A w S).Names
    ((next A w S).pair (packets E (displaced A w S))) (Equiv.refl (ι ⊕ ι)) where
  order x i := by
    by_cases h : x ∈ S <;> simp [Scene.pair,packets,result,next,displaced,h]
  rows _ := rfl

variable (F : Process (blank E X) (packets E w) q r)
  (G : Process (packets E (displaced A w S)) (blank E X) s t)

def raise (R : X → Matrix ι ι E) (hR : ∀ x, R x * A.rows x = 1)
    (same : ∀ x ∈ S, A.rows x = B)
    (inside : ∀ x ∈ S, A.order x ≤ w x)
    (outside : ∀ x ∉ S, ∀ i k, w x i ≤ A.order x k) :
    Process A (next A w S) (join (join (voidOrder X) q) s) (join t (join (voidOrder X) r)) := by
  let Q := quotient A w S B R hR same inside outside
  have hQ : Q.val.UnitVolume := Q.property.2
  have lift (i j : ι ⊕ ι) : lower i j → side true i j := by
    rcases i with i|i <;> rcases j with j|j <;> simp [lower,side]
  exact F.around (Q.val.rename (Scene.names_self _) (split_result _ _ _) lift)
    (hQ.rename _ _ _) G

def decrease (P : Matrix ι ι E) (hP : B * P = 1)
    (same : ∀ x ∈ S, A.rows x = B)
    (inside : ∀ x ∈ S, w x ≤ A.order x)
    (outside : ∀ x ∉ S, ∀ i k, A.order x i ≤ w x k) :
    Process A (next A w S) (join (join (voidOrder X) q) s) (join t (join (voidOrder X) r)) := by
  let Q := graph A w S B P hP same inside outside
  have hQ : Q.val.UnitVolume := Q.property.2
  have lift (i j : ι ⊕ ι) : upper i j → side false i j := by
    rcases i with i|i <;> rcases j with j|j <;> simp [upper,side]
  exact F.around (Q.val.rename (Scene.names_self _) (split_result _ _ _) lift)
    (hQ.rename _ _ _) G

#print axioms raise
#print axioms decrease
end Exchange
end ErdosWoods.Comparison.Orders.Filtration
