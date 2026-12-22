import SpectralMean
import SelectedSampleCosts

/-!
# Reading a sampled displacement on the monomial flag

The valuation of the zeroth diagonal entry is independent of the
level after normalization. In particular, the increase in the
determinant and the depth required on each symmetric coordinate
use the same sample throughout the panel.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative.ShiftAt
open NumberField Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Four.Spectral (Ratio)
open ErdosWoods.Comparison.Orders.Symmetric (Rows)
open Selected
variable {q : Ratio} {p : Nat.Primes} {u : ℝ} {E : Type} [Field E] [NumberField E]
  (T : ShiftAt q p u) (P : Prism p E) (i : Slot p E)

theorem entry :
    VExact p.val (P.ev i (bracket P T.x 0)) (2 * ((p.val:ℝ)^i.1 * motion q p u)) := by
  rw [bracket_ev i (norm_le T.val T.pos)]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (T.val.pow (p.val^i.1)).pow 2

include i in
theorem nonzero (a : Fin 2) : bracket P T.x a ≠ 0 := by
  fin_cases a
  · intro he
    exact (T.entry P i).ne ((congrArg (P.ev i) he).trans (map_zero _))
  change (1:P.R) ≠ 0
  intro he
  exact one_ne_zero (α:=ℂ_[p]) (by simpa only [map_one,map_zero] using congrArg (P.ev i) he)

theorem cost : P.w i (bracket P T.x 0) = u * flagRate q p.val := by
  rw [w_exact (T.entry P i),discount,motion,flagRate]
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp

theorem monomial {n : ℕ} (k : Rows n) :
    P.w i (Jet.monomial (bracket P T.x) k) = k.val * (u * flagRate q p.val) := by
  change P.w i (bracket P T.x 0 ^ k.val * 1 ^ (n-k.val)) = _
  rw [one_pow,mul_one,P.w_pow,T.cost]

end ErdosWoods.Comparison.Orders.Relative.ShiftAt
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


open ErdosWoods.Comparison.Orders.Symmetric (depthShift)
open Haar (sample sampleShift)

def taps (q : Ratio) (p : Nat.Primes) (w : ℝ) {n : ℕ} (k : Rows n) :=
  k.val * (w * flagRate q p.val)

theorem taps_pos (q : Ratio) (p : Nat.Primes) {w : ℝ} (hw : 0 ≤ w) {n : ℕ} (k : Rows n) :
    0 ≤ taps q p w k :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hw (flagRate_nonneg _ p.property))

theorem tap_identity (q : Ratio) (p : Nat.Primes) {w : ℝ} {n : ℕ} (k : Rows n) :
    taps q p w k = n * (w * flagRate q p.val / 2) +
      (2*(k.val:ℝ)-n) * (w * flagRate q p.val / 2) := by
  unfold taps
  ring

def diagAt {q : Ratio} (P : Prism v.resPrime E) (B : Band) :=
  bracket P (sampleShift q v.resPrime B).x

omit [IsGalois ℚ E] in
theorem tap_bound {q : Ratio} (P : Prism v.resPrime E) (i : Jets.Slot v.resPrime E)
    {B : Band} {w : ℝ} (hw : (sample B:ℝ)/B.lo ≤ w) {n : ℕ} (k : Rows n) :
    P.w i (Jet.monomial (diagAt v (q:=q) P B) k) ≤ B.lo * taps q v.resPrime w k := by
  rw [diagAt,ShiftAt.monomial,taps]
  have hh := (div_le_iff₀ B.pos).mp hw
  calc
    _ ≤ k.val * (w * B.lo * flagRate q v.resPrime.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
        (flagRate_nonneg _ v.resPrime.property)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem tapped_depth (s : Size) (T : ShiftAt (Row.ratio y j) v.resPrime u)
    (i : Jets.Slot v.resPrime E) :
    depthShift D.Q (r.tappedAt v D T s) i =
      depthShift D.Q (r.plainAt v D s u) i + u * flagRate (Row.ratio y j) v.resPrime.val / 2 := by
  have hd : (Matrix.diagonal (bracket D.Q T.x)).det = bracket D.Q T.x 0 := by
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    exact mul_one _
  unfold depthShift tappedAt
  rw [Matrix.det_mul,Matrix.det_mul,← RingHom.map_det,FlagBasis.det_inverse,map_one,one_mul,
    hd,D.Q.w_mul (r.plainAt_det v D s u i) (T.entry D.Q i).ne,T.cost,add_div]

#print axioms tap_bound
#print axioms tapped_depth
end ErdosWoods.Comparison.Orders.Radicals
