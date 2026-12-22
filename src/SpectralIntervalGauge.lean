import SpectralSignedFactor

/-!
# The admissible gauge for a pair of conjugate labels

Only the order of the actual bands enters compatibility. The metric can
therefore come from a fixed set of reference endpoints.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

namespace Intervals
variable [Fintype D] (J : Intervals D) {i j : D} {s : Finset D}

open OrderDual OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
variable (u : Signs D) {band : D → Band}

open scoped ComplexConjugate

theorem unit (h : Compatible u band) :
    ((J.R u)⁻¹)ᵀ * J.G u * (J.R u)⁻¹ = 1 := by
  rw [← J.R_gram,←Matrix.mul_assoc,←transpose_mul,
    mul_nonsing_inv _ (J.ordered u h).regular,transpose_one,Matrix.one_mul,
    mul_nonsing_inv _ (J.ordered u h).regular]

def gauge (h : Compatible u band) : Gauge band where
  G := J.G u
  K := J.K u
  L := J.L u
  U := (J.R u)⁻¹
  herm := J.G_symm u
  symm := J.K_symm u
  posL i := by simp only [L,of_apply,ite_true]; exact J.factor_diag _ _
  posU i := by rw [(J.ordered u h).inverse_diag]; exact inv_pos.mpr ((J.ordered u h).pos _)
  triangularL := J.later u h
  triangularU := (J.ordered u h).inverse_support
  unit := by
    convert J.unit u h using 1
    ext i j
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  schur := J.schur u h

def Signs.entry (z : ℂ) (i : D) := if u.neg i then conj z else z

theorem entry (z : ℂ) (i j : D) :
    J.G u i j * (conj (u.entry z i) * u.entry z j).re -
    J.K u i j * (u.entry z i * u.entry z j).re = J.form i j * ‖z‖^2 := by
  rw [Complex.sq_norm]
  cases hi : u.neg i <;> cases hj : u.neg j <;>
    simp [G,K,Signs.entry,hi,hj,Complex.normSq_apply]

theorem value (h : Compatible u band) (z : ℂ) :
    (J.gauge u h).value (u.entry z) = (∑ i, J.mass i) * ‖z‖^2 := by
  simp only [Gauge.value,gauge,J.entry,←sum_mul,J.row_mass]

theorem trace (h : Compatible u band) :
    ∑ i, (J.gauge u h).G i i = ∑ i, J.form i i := by
  simp [gauge,G]

theorem log_lower (h : Compatible u band) (i : D) :
    log ((J.gauge u h).L i i) = log (J.factor (!u.neg i) i i) := by
  simp [gauge,L]

theorem log_upper (h : Compatible u band) (i : D) :
    log ((J.gauge u h).U i i) = -log (J.factor (u.neg i) i i) := by
  simp only [gauge,(J.ordered u h).inverse_diag,log_inv]
  rfl

#print axioms value
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
