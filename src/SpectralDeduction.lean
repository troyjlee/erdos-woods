import SpectralCoverage

/-!
# One stage of the two-column comparison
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
  (L H N : ℕ) (f : ℕ → ℝ) (frame : ℝ)

def errorBound (E : Type) [Field E] [NumberField E] (s : Size) (n K m : ℕ)
    (a b : ℝ) :=
  copies E s n K m * a + copies E s n K m * b

theorem error (hy : Row.Ready y s.cut) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (P.bundle R L H N f frame).error ≤
    errorBound E s n K m a b +
      (V.charge r F (frequencyCost F) n p - r.gridTarget F (V.trace F) (2*m)) + frame := by
  unfold Bundle.error errorBound
  rw [← mul_add]
  linarith only [P.combined R L H N f frame ha hb,P.metricError R L H N f frame hy]

theorem compare (hy : Row.Ready y s.cut) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : F.Follows (V.trace F) L H N f) (hs : r.Covered F (V.trace F) H N S)
    (raw : (P.bundle R L H N f frame).lhs ≤ (P.bundle R L H N f frame).rhs) :
    r.priceScale (2*m) * r.gap s S ≤
      traceScale E (2*m) * F.gridCharge (V.trace F) L H N f S +
      boardLoss F (V.trace F) E (2*m) +
      (errorBound E s n K m a b +
        (V.charge r F (frequencyCost F) n p - r.gridTarget F (V.trace F) (2*m)) + frame) := by
  refine r.price_le F (V.trace F) (2*m) hs ?_
  exact ((P.bundle R L H N f frame).reduce (P.conserved R L H N f frame h) raw).trans
    (add_le_add le_rfl (P.error R L H N f frame hy ha hb))

theorem calibrated (hy : Row.Ready y s.cut) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : F.Follows (V.trace F) L H N f) (hs : r.Covered F (V.trace F) H N S)
    (raw : (P.bundle R L H N f frame).Calibrated E) :
    r.priceScale (2*m) * r.gap s S ≤
      traceScale E (2*m) * F.gridCharge (V.trace F) L H N f S +
      boardLoss F (V.trace F) E (2*m) +
      (errorBound E s n K m a b +
        (V.charge r F (frequencyCost F) n p - r.gridTarget F (V.trace F) (2*m)) + frame) :=
  P.compare R L H N f frame hy ha hb h hs raw.filtered

#print axioms calibrated
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
