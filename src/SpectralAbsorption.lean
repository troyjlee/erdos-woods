import SpectralAllowance
import SelectedBillBudget

/-!
# Simultaneous absorption of the filtered packet errors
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
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)
  (L H N : ℕ) (f : ℕ → ℝ)

variable {ε : ℝ}

def frameCost (ε : ℝ) :=
  log (operatorBound E s n K m) * P.inputMass + J (2*m) * ε

theorem frame_small (h :
    allowance E s n K C (Fintype.card V.B.Label) m ≤ J (2*m) * ε) :
    boardLoss F (V.trace F) E (2*m) + P.frameCost ε ≤ 2 * J (2*m) * ε := by
  have he := mul_le_mul_of_nonneg_right P.inputMass_le
    (add_nonneg (log_nonneg (operator_one E s n K m)) zero_le_one)
  rw [frameCost]
  unfold allowance at h
  linarith only [P.loss_le,he,h]

omit [IsGalois ℚ E] in
theorem leaf_small (he : 0 < ε)
    (h : factor E s n K * (a+b) ≤ 2 * (m:ℝ)^2 * ε) :
    errorBound E s n K m a b ≤ 2 * J (2*m) * ε := by
  have hf := factor_pos E s n K
  have hp := mul_le_mul_of_nonneg_left h (copies_nonneg E s n K m)
  have hc := mul_le_mul_of_nonneg_right (factor_bound E s n K m) he.le
  apply le_of_mul_le_mul_left _ hf
  unfold errorBound
  linarith only [hc,hp]

include P in
theorem charge_small (hn : 0 < n) (hf : F.Narrow) (h : 4*A.domain.hi ≤ V.H)
    (he : 0 ≤ V.ε)
    (hc : clipError r s n ≤ ε) (hw : widthFactor E A C n * V.ε ≤ ε) :
    V.charge r F (frequencyCost F) n p - r.gridTarget F (V.trace F) (2*m) ≤
      2 * J (2*m) * ε := by
  have hz : Z ≤ m*C := by have := V.large; nlinarith only [this]
  have hb := V.bill_price r F P.rounds hn hf h he hz
  have hj : 0 ≤ J (2*m) := by unfold J; positivity
  have hl := mul_le_mul_of_nonneg_left (add_le_add hc hw) hj
  unfold gridTarget traceScale priceScale
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hb hl ⊢
  linarith only [hb,hl]

theorem charge_trace (he : 0 < ε)
    (hp : F.gridCharge (V.trace F) L H N f S ≤ 2*ε) :
    traceScale E (2*m) * F.gridCharge (V.trace F) L H N f S ≤
      24 * r.priceScale (2*m) * ε := by
  have ht : 0 ≤ traceScale E (2*m) := by unfold traceScale Symmetric.rank; positivity
  have hl := mul_le_mul_of_nonneg_right (r.traceScale_bound (2*m)) he.le
  linarith only [hl,mul_le_mul_of_nonneg_left hp ht]

#print axioms charge_small
#print axioms frame_small
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
