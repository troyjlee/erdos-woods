import SpectralFunded
import SpectralReadingBlock

/-!
# The simultaneous marker allowance for a batch of typed coordinates
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cascade
open scoped ComplexConjugate Classical Topology BigOperators
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : ℚ}
    (r : Radicals t E)
variable {D : Type} {g : D → Gal(E/ℚ)} {B : D → Band}
variable [Fintype D]
local notation "ΣE" => E →+* ℂ
open Cone WindowPrice
namespace Readings
variable (a : Readings g B)
open Filter

variable {X b : Type} [Fintype X] [Fintype b] [Nonempty b]
    {A : Env X} {I : Sector} {x : b → X → 𝓞 E}
    {e κ Y δ : ℝ} (he : 0 ≤ e) (hk : 0 < κ)
    (hx : ∀ k, A.Typed I (x k)) (z : b → D → ℝ)

def groupTest (g : D → Gal(E/ℚ)) (B : D → Band) :=
  ∑ i, ∑ k, Jet.leaf (g i)⁻¹ (hx k) ((Tree.pad (B i) e he).scale κ hk) (z k i)

theorem funded (h : a.Fits e Y δ)
    (hp : (𝔼 k, energy (fun u => (x k u:E))) ≤ exp Y ^ 2) :
    Funded hk (groupTest he hk hx z g B)
      (I.mass * (Fintype.card b *
        (meanFee g B + Axis.total B * (Y + log (2*π*exp 1)/2) + δ))) := by
  refine ⟨b,inferInstance,fun k => a.block he Y (hx k) (z k),?_,?_⟩
  · simp only [block_test,groupTest]
    rw [sum_comm]
  · simp only [block_fee,←mul_sum]
    exact mul_le_mul_of_nonneg_left (a.sum_le he _ h hp) I.mass_pos.le

#print axioms funded
end Readings

end ErdosWoods.Comparison.Orders.Radicals
