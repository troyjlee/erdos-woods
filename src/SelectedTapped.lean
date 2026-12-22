import SelectedIntegralFrame
import SelectedMoving
import RelativePacket

/-!
# Agreement after integral flag coordinates and a common diagonal

The matrix multiplication in the relative history first uses the
inverse flag frame, then a Teichmüller diagonal. Both matrices descend
exactly. Only the coefficient matrices need slotwise jet congruences.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Matrix Finset Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

open ErdosWoods.Comparison.Four.Spectral
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot

namespace Descent

theorem Restriction.bracket_map {p : Nat.Primes} {F E : Type}
    [Field F] [Field E] [NumberField F] [NumberField E]
    {f : F →+* E} {P : Prism p F} {Q : Prism p E} (m : Restriction f P Q)
    (x : ℂ_[p]) : m.map ∘ Relative.bracket P x = Relative.bracket Q x := by
  funext i
  fin_cases i
  · exact m.teich _ _
  exact map_one _

end Descent

namespace Radicals
open Selected Relative Descent Haar
variable {q : Ratio} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals q.value E) (v : FinPlace E) {u : ℝ}
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt q v.resPrime u)

def plainAt (s : Size) (u : ℝ) : Jets.Slot v.resPrime E → Pairing D.Q.R :=
  absoluteMatrix (extend v.embedding) (r.table v s u) r.coeff.val.toRingHom D.Q

def tappedAt (s : Size) (j : Jets.Slot v.resPrime E) :=
  r.plainAt v D s u j *
    (D.Q.of.mapMatrix (r.integralFrame v).inverse * Matrix.diagonal (bracket D.Q T.x))

theorem plainAt_det (s : Size) (u : ℝ) (j : Jets.Slot v.resPrime E) :
    D.Q.ev j (r.plainAt v D s u j).det ≠ 0 := by
  unfold plainAt absoluteMatrix
  rw [← RingHom.map_det,D.Q.ev_of,constants,← RingHom.map_det]
  let g := (embeddings (extend v.embedding)).symm j.2
  change j.2 (g.symm ((scaled (r.table v s u (restrictSlot r.coeff.val.toRingHom j))).det:E)) ≠ 0
  exact (map_ne_zero _).mpr ((map_ne_zero_iff _ g.symm.injective).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr (r.table_det v s u _)))

theorem tap_agreement {s : Size} (hu : 1 ≤ u) {L : List (r.Request v)}
    (hL : L.Perm (r.period v s u)) :
    Agree D.Q (liftRows D.m (r.relativeAt v D T s)) (r.tappedAt v D T s)
      (expand r.coeff.val.toRingHom L) := by
  have hc : ∀ j, (expand r.coeff.val.toRingHom L).count j ≤ 2 := by
    intro j
    rw [expand_count,hL.count_eq]
    exact packet_le_two s _ _ hu _
  have ha := (agreement (extend v.embedding) (r.table v s u) D.m D.U D.V D.compat _ hc).diagonal
    (D.P.of.mapMatrix (r.frameAt v).inverse) (bracket D.P T.x)
  rw [r.frame_inverse_map v D.m,D.m.bracket_map] at ha
  change Agree D.Q (liftRows D.m (fun i => r.relativeAt v D T s i))
    (fun j => r.tappedAt v D T s j) _
  simpa only [relativeAt,displace,coords,tappedAt,plainAt,Matrix.mul_assoc] using ha

theorem tapped_history {s : Size} (hu : 1 ≤ u) {L : List (r.Request v)}
    (hL : L.Perm (r.period v s u))
    {U : Pairing D.P.R} {x : ℝ} {y : ℕ → ℝ}
    (H : History D.P (r.relativeAt v D T s) L U x y) :
    ∃ U' y', History D.Q (r.tappedAt v D T s) (expand r.coeff.val.toRingHom L)
      U' (r.lifts.degree * (x + correction E D.P L)) y' :=
  (r.tap_agreement v D T hu hL).expand_history
    (block_length r (extend v.embedding)) D.hom H

end Radicals
end ErdosWoods.Comparison.Orders
