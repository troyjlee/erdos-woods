import SpectralBranch

/-!
# Size of the complete raising and lowering operations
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

namespace Exchange
variable (A : Scene E X ι) (u : X → ι → ℕ) (S : Set X) (B : Matrix ι ι E)
  {F : Process (blank E X) (packets E u) q r}
  {G : Process (packets E (displaced A u S)) (blank E X) s t}
  {a : ℝ}

theorem raise_bound (R : X → Matrix ι ι E) (hR : ∀ x, R x * A.rows x = 1)
    (same : ∀ x ∈ S, A.rows x = B)
    (inside : ∀ x ∈ S, A.order x ≤ u x)
    (outside : ∀ x ∉ S, ∀ i k, u x i ≤ A.order x k)
    (hf : F.Bounded w a) (hg : G.Bounded w b) (hb : Controls w B d) :
    (raise A u S B F G R hR same inside outside).Bounded w (a*((d+1)*b)) := by
  let Q := quotient A u S B R hR same inside outside
  have he : Q.val.Bounded w (d+1) := by
    unfold Move.Bounded
    rw [Q.property.1]
    exact hb.lower
  unfold raise
  exact Process.Bounded.around hf (he.rename _ _ _) _ hg

theorem decrease_bound (P : Matrix ι ι E) (hP : B * P = 1)
    (same : ∀ x ∈ S, A.rows x = B)
    (inside : ∀ x ∈ S, u x ≤ A.order x)
    (outside : ∀ x ∉ S, ∀ i k, A.order x i ≤ u x k)
    (hf : F.Bounded w a) (hg : G.Bounded w b) (hp : Controls w P d) :
    (decrease A u S B F G P hP same inside outside).Bounded w (a*((d+1)*b)) := by
  let Q := graph A u S B P hP same inside outside
  have he : Q.val.Bounded w (d+1) := by
    unfold Move.Bounded
    rw [Q.property.1]
    exact hp.neg.upper
  unfold decrease
  exact Process.Bounded.around hf (he.rename _ _ _) _ hg

#print axioms raise_bound
#print axioms decrease_bound
end Exchange
end ErdosWoods.Comparison.Orders.Filtration
