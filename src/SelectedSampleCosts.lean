import SelectedExpandedFee
import SelectedRefinement
import RelativeVolume

/-!
# Sampled costs on the absolute request lists

The common, interaction and different terms are constant on clean
panels. Only the actual reading and the flag require refinement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected Relative Descent Local Haar
open scoped Classical Topology

variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  {s : Size} {extra : Finset ℝ} (R : Division (base v.resPrime) (cuts s v.resPrime extra))

theorem estimate_common (C : Slot → ℝ) :
    R.estimate (commonSum s v C) =
      ∑ b, ∑ x ∈ Selected.slots s b, (x.mass s:ℝ) * C x := by
  refine R.estimate_exact (commonAt_total s _ C) ?_
  intro I hI u hu w hw
  refine sum_congr rfl fun i hi => sum_congr rfl fun b _ => ?_
  rw [commonAt,commonAt,(R.clean I hI).active hu hw (mem_range.mp hi) b,
    (R.clean I hI).multiplicity hu hw (mem_range.mp hi) b]

theorem estimate_packet (K : List (r.Request v) → ℝ) {m : ℝ}
    (h : Total 1 v.resPrime.val (fun u => K (r.period v s u)) m) :
    R.estimate (fun u => K (r.period v s u)) = m := by
  refine R.estimate_exact h fun I hI u hu w hw => congrArg K ?_
  exact (R.clean I hI).packet hu hw (r.branch (extend v.embedding))

theorem estimate_correction :
    R.estimate (fun u => Descent.correction E D.P (r.period v s u)) =
      Descent.change s v.resPrime E :=
  r.estimate_packet v R _ (correction_total r D.P (extend v.embedding) s)

variable [IsGalois ℚ E]

theorem estimate_contact :
    R.estimate (fun u => Symmetric.interaction D.Q (r.requests v s u)) =
      r.lifts.degree * (log v.resPrime.val * Prices.contact s v.resPrime.val +
        Descent.change s v.resPrime E) :=
  r.estimate_packet v R
    (fun L => Symmetric.interaction D.Q (expand r.coeff.val.toRingHom L.reverse))
    (contact_total r D.P (extend v.embedding) s D.m D.hom
      (fun u => (r.period v s u).reverse) (fun _ => List.reverse_perm _))

theorem estimate_fee :
    R.estimate (fun u => Haar.fee D.Q (r.requests v s u)) =
      r.lifts.degree * (log v.resPrime.val * Prices.fee s v.resPrime.val +
        Descent.change s v.resPrime E) :=
  r.estimate_packet v R
    (fun L => Haar.fee D.Q (expand r.coeff.val.toRingHom L.reverse))
    (fee_expand_total r D.P (extend v.embedding) s D.m D.hom
      (fun u => (r.period v s u).reverse) (fun _ => List.reverse_perm _))

theorem estimate_packetFloor :
    R.estimate (r.packetFloor v D s) =
      r.lifts.degree * (log v.resPrime.val * R.estimate (valueAt s j (Row.ratio y j) v)
        - (r.movement s v + r.finitePart v s) + Descent.change s v.resPrime E) := by
  have he := R.estimate_congr (r.rawSum v s) (fun u =>
      log v.resPrime.val * valueAt s j (Row.ratio y j) v u -
        commonSum s v (pole (Row.ratio y j) v) u) (fun u hu => r.rawSum_eq v s hu.1)
  rw [Division.estimate_sub,Division.estimate_scale,estimate_common,r.polarPart] at he
  unfold packetFloor
  rw [Division.estimate_scale,Division.estimate_add,he,r.estimate_correction v D R]

variable (s : Size) (extra : Finset ℝ)

theorem packetFloor_limit :
    Tendsto (fun n => (refining s (Row.ratio y j) v extra n).estimate (r.packetFloor v D s))
      atTop (𝓝 (r.lifts.degree * (r.volumeLog s (reading j (Row.ratio y j)) v -
        r.finitePart v s + Descent.change s v.resPrime E))) := by
  simp_rw [r.estimate_packetFloor v D]
  rw [volumeLog,sub_sub,mul_comm _ (log _)]
  exact (((((reading_limit s j (Row.ratio y j) v extra).const_mul _).sub_const _).add_const _).const_mul _)

theorem packetNet_limit :
    Tendsto (fun n => (refining s (Row.ratio y j) v extra n).estimate
      (fun u => r.packetFloor v D s u - Haar.fee D.Q (r.requests v s u)))
      atTop (𝓝 (r.lifts.degree * (r.volumeLog s (reading j (Row.ratio y j)) v -
        r.finitePart v s - log v.resPrime.val * Prices.fee s v.resPrime.val))) := by
  simp_rw [Division.estimate_sub,r.estimate_fee v D]
  convert (r.packetFloor_limit v D s extra).sub_const
    (r.lifts.degree * (log v.resPrime.val * Prices.fee s v.resPrime.val +
      Descent.change s v.resPrime E)) using 2
  ring

#print axioms estimate_contact
#print axioms packetNet_limit
end ErdosWoods.Comparison.Orders.Radicals
