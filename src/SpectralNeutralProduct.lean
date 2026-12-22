import SpectralMixedTotal
import SpectralPureDrop

/-!
# Multiplying the true block log lengths by the neutral depths
-/

set_option autoImplicit false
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

open Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Tuning roundSize stretch sizeOfRow
  rowSq rowNorm size_pos size_sq round_le rho_mul rho_one)

open ErdosWoods.Comparison.Orders.Symmetric (normalizedRho normalized_perp pivotSq pivotSq_pos
  upperRows rho_det_one)
open ErdosWoods.Comparison.Orders.Metric (insertBlock insertBlock_map insertBlock_mul
  insertBlock_det insertBlock_one predictionMatrix mapped perp gs)
variable (U : Pairing (𝓞 E)) (σ : E →+* ℂ)

variable {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
open ErdosWoods.Comparison.Orders.Metric (predecessors prior rowOrder stack weighted scales balance)

variable (t₀ : Index P.plan.process.grade → ℝ) (w : ℝ)
  {u : ℝ} (hu : 0 ≤ u)

variable {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

def blockOrders (i : Index P.plan.process.grade) (x : Board E F) :=
  ∑ k : Rows (P.Dimensions i), P.vector x ⟨i,k⟩

def blockLength (i : Index P.plan.process.grade) :=
  boardLength F (Function.curry (P.blockOrders i))

theorem main_length :
    P.blockLength (Index.main P.plan.process.grade) =
      (Fintype.card Gal(E/ℚ):ℝ) * (((2*m:ℕ):ℝ) * Symmetric.rank (2*m) *
        F.logarithmic (fun I => (V.trace F I:ℝ))) := by
  have h (g) (I) : (P.blockOrders (Index.main P.plan.process.grade) (g,I):ℝ) =
      ((2*m:ℕ):ℝ) * Symmetric.rank (2*m) * (V.trace F I:ℝ) := by
    rw [blockOrders,Nat.cast_sum]
    exact V.main_sum_eq r F (g,I)
  simp only [blockLength,boardLength,Function.curry,h,Layout.logarithmic,sum_const,
    card_univ,nsmul_eq_mul,mul_sum,mul_assoc]

theorem scalar_length (i : P.plan.Out) :
    P.blockLength (Index.scalar P.plan.process.grade i) =
      boardLength F (Function.curry (P.residual i)) := by
  have h : P.blockOrders (Index.scalar P.plan.process.grade i) = P.residual i := by
    funext x
    let : Unique (Rows (P.Dimensions (Index.scalar P.plan.process.grade i))) :=
      inferInstanceAs (Unique (Fin 1))
    rw [blockOrders,Fintype.sum_unique]
    rfl
  rw [blockLength,h]

theorem main_offset_product (h : F.Enough (V.trace F)) :
    let z := Index.main P.plan.process.grade
    P.savedDepth hu z * P.blockLength z = boardBase F (V.trace F) E (2*m) := by
  dsimp only
  rw [P.saved_main hu h,P.main_length,boardBase,traceScale]
  ring

variable (S Q Y)
theorem scalar_offset_product (i : P.plan.Out) :
    let z := Index.scalar P.plan.process.grade i
    P.savedDepth hu z * P.blockLength z =
      (frequencyProfile F S Q Y (P.residual i)).product := by
  have ne : (Module.finrank ℚ E:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hh := (eq_div_iff ne).mpr (P.saved_scalar hu i)
  dsimp only
  rw [P.scalar_length,hh,field_size,frequencyProfile]
  ring

theorem net_product (h : F.Enough (V.trace F)) :
    ∑ z, P.savedDepth hu z * P.blockLength z =
      boardBase F (V.trace F) E (2*m) +
        ∑ i, (frequencyProfile F S Q Y (P.residual i)).product := by
  rw [← Equiv.sum_comp (Index.forget P.plan.process.grade).symm,Fintype.sum_option]
  exact congrArg₂ (· + ·) (P.main_offset_product hu h)
    (sum_congr rfl fun i _ => P.scalar_offset_product hu S Q Y i)

#print axioms net_product

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
