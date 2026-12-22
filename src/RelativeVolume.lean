import RelativeTerminal

/-!
# The exact integral of the packet lower bound

The polar part is the sum of the movement and the finite part of
the mark heights. Keeping the latter separate makes the correction
in the global product formula explicit.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Descent Local Haar
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E)
  {s : Size} {u : ℝ} {x : Slot} {b : Bool} {i n : ℕ}
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt (Row.ratio y j) v.resPrime u)

open Finset

theorem readSum_total (s : Size) :
    let q := Row.ratio y j
    let L := reading j q v
    Total 1 v.resPrime.val (readSum s j q v) (s.layers L.one L.two) :=
  readAt_total s v.resPrime _ _ (profile_integrable s j v.resPrime.val _)

def finitePart (s : Size) : ℝ :=
  ∑ b, ∑ x ∈ Selected.slots s b, (x.mass s:ℝ) * finiteLog v (r.mark x)

theorem polarPart (s : Size) :
    (∑ b, ∑ x ∈ Selected.slots s b, (x.mass s:ℝ) * pole (Row.ratio y j) v x) =
      r.movement s v + r.finitePart v s := by
  rw [movement_eq,finitePart,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_add,common,sub_add_cancel]

theorem rawSum_total (s : Size) :
    Total 1 v.resPrime.val (r.rawSum v s)
      (r.volumeLog s (reading j (Row.ratio y j)) v - r.finitePart v s) := by
  have hc := commonAt_total s v.resPrime (pole (Row.ratio y j) v)
  rw [r.polarPart v s] at hc
  have h := ((readSum_total (y:=y) (j:=j) v s).scale (log v.resPrime.val)).add (hc.scale (-1))
  rw [mul_comm (log _),neg_one_mul,← sub_eq_add_neg,← sub_sub] at h
  refine h.onBand (by exact_mod_cast v.resPrime.property.one_le) fun t he => ?_
  rw [r.rawSum_eq v s he.1,neg_one_mul,← sub_eq_add_neg]
  rfl

variable [IsGalois ℚ E]

def packetFloor (s : Size) (u : ℝ) :=
  r.lifts.degree * (r.rawSum v s u + Descent.correction E D.P (r.period v s u))

theorem packetFloor_total (s : Size) :
    Total 1 v.resPrime.val (r.packetFloor v D s)
      (r.lifts.degree * (r.volumeLog s (reading j (Row.ratio y j)) v -
        r.finitePart v s + Descent.change s v.resPrime E)) :=
  ((r.rawSum_total v s).add (correction_total r D.P (extend v.embedding) s)).scale _

theorem sample_history (hy : Row.Ready y s.cut) {t : ℚ}
    (hu : (t:ℝ) ∈ Set.Ico (1:ℝ) v.resPrime.val) :
    ∃ (S : ShiftAt (Row.ratio y j) v.resPrime t), ∃ M z g,
      Symmetric.History D.Q (r.tappedAt v D S s) (r.requests v s t) M z g ∧
        r.packetFloor v D s t ≤ z := by
  obtain ⟨S⟩ := shiftAt_exists (Row.ratio y j) v.resPrime (zero_le_one.trans hu.1)
  exact ⟨S,r.absolute_exists v D S hy hu⟩

#print axioms packetFloor_total
#print axioms sample_history
end ErdosWoods.Comparison.Orders.Radicals
