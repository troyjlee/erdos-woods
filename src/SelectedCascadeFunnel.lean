import SelectedCascadeParcel
/-! Each reflected correction has a spare incoming edge on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D]
  {R : S.Run T L} {Δ : Finset D}
open Jacobi.Trail Tape


namespace Plot
variable {C : Plot S T Δ}
namespace Installed
variable (I : Installed C R)

open Matrix
variable {z : Point Δ N → Batch R} {s : Sector} {t b : ℝ}
  {p : Batch R → Prop} (h : Sink C z s t b p)

include h


theorem wire {c : Hop Δ N} {q} (hc : P.sector c.1 = s)
    (ht : (board P Δ).age (src c) = t) (hq : Tiny L q (b + 4*C.U)) :
    p (constant R q * ∑ e,
      I.table.turn (src c) (src e) * I.table.mask (board P Δ) I.vars t e *
        (I.table.low *ᵥ z) (dst e)) := by
  rw [mul_sum]
  apply h.sum
  intro e _
  rw [I.mask_eq]
  change p (constant R q * (constant R (I.kit.turn (src c) (src e)) *
    constant R (I.mask t e) * (I.table.low *ᵥ z) (dst e)))
  by_cases hm : I.mask t e = 0
  · simpa [hm] using h.zero
  by_cases hg : I.kit.turn (src c) (src e) = 0
  · simpa [hg] using h.zero
  have hj := I.sparse.turn _ _ hg
  simp only [mulVec,dotProduct,mul_sum]
  apply h.sum
  intro j _
  change p (constant R q * (constant R (I.kit.turn (src c) (src e)) *
    constant R (I.mask t e) * (constant R (I.kit.low (dst e) j) * z j)))
  by_cases hl : I.kit.low (dst e) j = 0
  · simpa [hl] using h.zero
  have hp := I.sparse.low _ _ hl
  simp only [← mul_assoc,← map_mul]
  apply h.pass
  · exact hp.1.tag.symm.trans (hj.tag.symm.trans hc)
  · rw [←hp.1.age,←Board.des,←hj.age,ht]
  exact (((hq.mul (I.unit.turn _ _)).mul (I.masked_tiny t e)).mul
    (I.unit.low _ _)).mono (by linarith only [I.sufficient hl])

theorem feed {c : Hop Δ N} {q} (hc : P.sector c.1 = s)
    (ht : (board P Δ).age (src c) = t) (hq : Tiny L q (b + 4*C.U)) :
    p (constant R q * I.table.feed (board P Δ) I.vars (letters R Δ) I.y z t c) := by
  rw [Kit.feed,sub_eq_add_neg,sub_eq_add_neg,mul_add,mul_add,mul_neg,mul_neg,←neg_mul,←neg_mul,←map_neg]
  exact h.add (h.add
    (h.taps I.label I.sparse.back I.unit.back hc ht hq)
    (h.taps source_base I.sparse.fore I.unit.fore hc ht hq.neg))
    (I.wire h hc ht hq.neg)

theorem reflect {q j} (hj : (board P Δ).tag j = s) (hq : Tiny L q b) :
    p (constant R q * I.table.reflect (board P Δ) I.vars (letters R Δ) I.y z t j) := by
  rw [Kit.reflect,mul_sum]
  apply h.sum
  intro c _
  rw [I.mask_eq]
  change p (constant R q * (constant R (I.kit.echo t j (dst c)) *
    constant R (I.mask t c) * _))
  by_cases hm : I.mask t c = 0
  · simpa [hm] using h.zero
  by_cases he : I.kit.echo t j (dst c) = 0
  · simpa [he] using h.zero
  simp only [← mul_assoc,← map_mul]
  apply I.feed h ((I.sparse.echo _ _ _ he).symm.trans hj) (I.masked hm)
  exact ((hq.mul (I.unit.echo _ _ _)).mul (I.ample t c)).mono (by linarith [C.positive])

#print axioms reflect
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
