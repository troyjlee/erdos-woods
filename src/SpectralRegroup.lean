import SpectralRename

/-!
# Associativity and interchange of independent row families
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Sum (inl inr)
open scoped Classical
variable {E : Type} [Field E] {ι κ ν μ X : Type}
  (A : Scene E X ι) (B : Scene E X κ) (C : Scene E X ν) (D : Scene E X μ)

namespace Scene
def lastSwap (ι κ ν : Type) : (ι ⊕ ν) ⊕ κ ≃ (ι ⊕ κ) ⊕ ν :=
  (Equiv.sumAssoc ι ν κ).trans (((Equiv.refl ι).sumCongr (Equiv.sumComm ν κ)).trans
    (Equiv.sumAssoc ι κ ν).symm)

omit [Field E] in
theorem names_self : A.Names A (Equiv.refl _) := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem names_assoc :
    ((A.pair B).pair C).Names (A.pair (B.pair C)) (Equiv.sumAssoc ι κ ν).symm where
  order := by rintro x (i|i|i) <;> rfl
  rows := by intro x; ext (i|i|i) (j|j|j) <;> rfl

theorem names_swap :
    ((A.pair B).pair C).Names ((A.pair C).pair B) (lastSwap ι κ ν) where
  order := by rintro x ((i|i)|i) <;> rfl
  rows := by intro x; ext ((i|i)|i) ((j|j)|j) <;> rfl

theorem names_interchange :
    ((A.pair B).pair (C.pair D)).Names ((A.pair C).pair (B.pair D))
      (Equiv.sumSumSumComm ι ν κ μ) where
  order := by rintro x ((i|i)|(i|i)) <;> rfl
  rows := by intro x; ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

end Scene

def join (q : X → ι → ℕ) (f : X → κ → ℕ) (x : X) := Sum.elim (q x) (f x)

theorem names_pack_assoc (q : X → κ → ℕ) (f : X → ν → ℕ) :
    ((A.pair (packets E q)).pair (packets E f)).Names (A.pair (packets E (join q f)))
      (Equiv.sumAssoc ι κ ν).symm := by
  unfold join
  rw [← packets_pair]
  exact Scene.names_assoc _ _ _

theorem names_pack_between (q : X → κ → ℕ) (f : X → μ → ℕ) :
    ((A.pair (packets E q)).pair (C.pair (packets E f))).Names
      ((A.pair C).pair (packets E (join q f))) (Equiv.sumSumSumComm ι ν κ μ) := by
  unfold join
  rw [← packets_pair]
  exact Scene.names_interchange _ _ _ _

end ErdosWoods.Comparison.Orders.Filtration
