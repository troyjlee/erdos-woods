import SpectralMeanPrice
import OrdersMarkers

/-!
# Realize a calibrated reading by ordinary marker windows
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

variable {X : Type} {A : Env X} {I : Sector} {x : X → 𝓞 E}
    {e κ : ℝ} (he : 0 ≤ e) (Y : ℝ) (hx : A.Typed I x) (z : D → ℝ)

def block : Block E A where
  D := D
  I := I
  x i u := g i • x u
  typed i := hx.post (fun v => g i • v)
  band i := Tree.pad (B i) e he
  top := z
  gauge σ := ((a.gauge σ).padded e he).rescale Y

omit [IsGalois ℚ E] in
theorem block_test (hk : 0 < κ) :
    (a.block he Y hx z).test hk =
      ∑ i, Jet.leaf (g i)⁻¹ hx ((Tree.pad (B i) e he).scale κ hk) (z i) := by
  simp only [Block.test,block,Jet.leaf,inv_inv]
  rfl

omit [IsGalois ℚ E] in
theorem block_arch (σ : ΣE) :
    (a.block he Y hx z).arch σ = fun u => evaluated σ g (x u:E) := by
  funext u i
  rfl

omit [IsGalois ℚ E] in
theorem block_fee [Fintype X] :
    (a.block he Y hx z).fee = I.mass * a.meanNode he (fun u => (x u:E)) Y := by
  simp only [Block.fee,block_arch]
  rfl

#print axioms block_test
#print axioms block_fee
end Readings

end ErdosWoods.Comparison.Orders.Radicals
