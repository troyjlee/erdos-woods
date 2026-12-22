import SpectralBoardStages
import SpectralMachineFlag
import SpectralIdeal

/-!
# The same block matrix for history costs and local flag tests
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (rho_one)
open Tree.Polar
variable {u : ℝ} (hu : 0 ≤ u)

def localFlags (v : FinPlace E) (k : Index P.plan.process.grade) :=
  (P.sheets hu k).flag (P.Dimensions k) v

theorem basis_acts (v : FinPlace E) :
    ActsByBlocks (P.basisMatrix (r.integralFrame v).direct) (P.localFlags hu v) := by
  intro z i k
  change Option P.plan.Out at i
  cases i with
  | none =>
    exact Metric.insertBlock_left P.permutation (rho (2*m) (r.integralFrame v).direct) k z
  | some l =>
    have hk : k = 0 := Subsingleton.elim (α:=Fin 1) _ _
    subst k
    refine (Metric.insertBlock_right P.permutation (rho (2*m) (r.integralFrame v).direct)
      l z).trans ?_
    change z ⟨Index.scalar _ l,0⟩ =
      ∑ j : Rows 0, rho 0 (1 : Pairing (𝓞 E)) 0 j * z ⟨Index.scalar _ l,j⟩
    rw [rho_one]
    simp [Matrix.one_apply]
    rfl

theorem stages_gauge (k : Index P.plan.process.grade) :
    (P.stages L₀ b₀ k).gauge (P.Dimensions k) = (P.localFlags hu v k).basis := by
  change Option P.plan.Out at k
  cases k <;> rfl

include hu in
theorem stages_gauges :
    P.basisMatrix (r.integralFrame v).direct =
      Jet.Stage.gauges P.Dimensions (P.stages L₀ b₀) := by
  ext ⟨k,i⟩ j
  have he (z : P.ColumnsOf → 𝓞 E) :
      ∑ l, P.basisMatrix (r.integralFrame v).direct ⟨k,i⟩ l * z l =
      ∑ l, Jet.Stage.gauges P.Dimensions (P.stages L₀ b₀) ⟨k,i⟩ l * z l := by
    rw [P.basis_acts hu v z k i,Jet.Stage.gauges,Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
      intro l _ h
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ h.symm])]
    simp only [Matrix.blockDiagonal'_apply_eq,P.stages_gauge L₀ b₀ hu]
  simpa [Pi.single_apply] using he (Pi.single j 1)

#print axioms basis_acts
#print axioms stages_gauges


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
