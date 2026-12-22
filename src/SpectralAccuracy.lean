import SpectralAbsorption

/-!
# Row bound for one accurately calibrated experiment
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

def Priced (ε : ℝ) :=
  let b' := P.bundle R L H N f (P.frameCost ε)
  b'.lhs ≤ b'.rhs

theorem priced_of_calibrated
    (h : (P.bundle R L H N f (P.frameCost ε)).Calibrated E) :
    P.Priced R L H N f ε := h.filtered

theorem gap_bound (hy : Row.Ready y s.cut) (he : 0 < ε)
    (hm : 0 < m) (hn : 0 < n) (hf : F.Narrow) (h : 4*A.domain.hi ≤ V.H)
    (hv : 0 ≤ V.ε)
    (hc : clipError r s n ≤ ε) (hw : widthFactor E A C n * V.ε ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : factor E s n K * (a+b) ≤ 2 * (m:ℝ)^2 * ε)
    (hl : allowance E s n K C (Fintype.card V.B.Label) m ≤ J (2*m) * ε)
    (ht : F.Follows (V.trace F) L H N f) (hs : r.Covered F (V.trace F) H N S)
    (hp : F.gridCharge (V.trace F) L H N f S ≤ 2*ε)
    (raw : P.Priced R L H N f ε) : r.gap s S ≤ 30 * ε := by
  have main := P.compare R L H N f (P.frameCost ε) hy ha hb ht hs raw
  have htrace := charge_trace (r:=r) L H N f he hp
  have hframe := P.frame_small hl
  have harch := P.charge_small hn hf h hv hc hw
  have hleaf := leaf_small he ha'
  have hj : 0 < 2*m := by omega
  have hs₁ : J (2*m) ≤ r.priceScale (2*m) :=
    le_mul_of_one_le_right (Symmetric.J_pos hj).le
      (by exact_mod_cast r.lifts.pos)
  apply le_of_mul_le_mul_left _ (r.priceScale_pos _ hj)
  linarith only [main,htrace,hframe,harch,hleaf,mul_le_mul_of_nonneg_right hs₁ he.le]

#print axioms gap_bound
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
