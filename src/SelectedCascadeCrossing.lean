import SelectedCascadeWater
import SelectedCascadeLiteralize
/-! Direct off-diagonal edges cost only one copy of the switch. -/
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

theorem upper {e k : Hop Δ N} (h : I.kit.up (src e) (src k) ≠ 0) :
    e = k ∨ (P.band e.1 e.2).hi < (P.band k.1 k.2).hi := by
  have hs := (I.sparse.up _ _ h).2
  rw [Kit.src_eq] at hs
  exact hs

theorem shift {e k : Hop Δ N} {j}
    (hu : I.kit.up (src e) (src k) ≠ 0)
    (hl : I.kit.low (dst k) j ≠ 0) :
    (board P Δ).tag j = P.sector e.1 ∧
    (board P Δ).age j + 1 = (board P Δ).age (src e) := by
  have a := (I.sparse.up _ _ hu).1
  have b := (I.sparse.low _ _ hl).1
  refine ⟨b.tag.symm.trans a.tag.symm,?_⟩
  rw [a.age,(board P Δ).des,← b.age]

theorem entry {e k : Hop Δ N} {j} {q}
    (hu : I.kit.up (src e) (src k) ≠ 0)
    (hl : I.kit.low (dst k) j ≠ 0)
    (hx : ¬ (src e = src k ∧ j = dst k))
    (hq : Tiny L q (C.debit k)) :
    C.Fragment R I.wave e.1 e.2 (constant R q * I.forward j) := by
  obtain ⟨hs,ht⟩ := I.shift hu hl
  cases j using hop_cases with
  | hr d =>
    rw [Board.age_root] at ht
    apply Fragment.guest d hs ht.symm
    exact hq.mono (by
      rw [debit]
      linarith only [I.first_hit hl,C.reserve,C.positive])
  | hs f =>
    rw [Kit.src_eq,dst_eq] at hx
    exact .relay f.1 f.2 hs (ht.symm.trans ((board P Δ).des f).symm)
      (hq.mono (C.transfer (I.upper hu) (Or.imp_left Eq.symm (I.below hl)) hx I.wide))

theorem straight (e k : Hop Δ N) (j) :
    C.Fragment R I.wave e.1 e.2
      (I.table.line (board P Δ) I.vars I.turn (src e) k j * I.forward j) := by
  rw [Kit.line]
  split
  · next h =>
    rw [Kit.src_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    apply Fragment.relay e.1 e.2 rfl rfl
    have ht := I.bill e
    rw [amount_dst] at ht
    simp only [demand,pressure,↓reduceIte]
    exact ht
  next hn =>
    rw [I.mask_eq]
    change C.Fragment _ _ _ _ (constant R I.δ *
      (constant R (I.kit.up (src e) (src k)) * constant R (I.mask _ k) *
        constant R (I.kit.low (dst k) j)) * I.forward j)
    by_cases hu : I.kit.up (src e) (src k) = 0
    · simp only [hu,map_zero,zero_mul,mul_zero]; exact .zero
    by_cases hl : I.kit.low (dst k) j = 0
    · simp only [hl,map_zero,zero_mul,mul_zero]; exact .zero
    simp only [←map_mul]
    apply I.entry hu hl hn
    exact (I.cost.mul (((I.unit.up _ _).mul (I.masked_tiny _ _)).mul
      (I.unit.low _ _))).mono (by rw [debit]; linarith)

#print axioms straight
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
