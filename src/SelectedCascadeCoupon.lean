import SelectedCascadeBill
/-! Bounds and support for a single edge of a programmed table. -/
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

abbrev table := I.kit.map (constant R)
abbrev vars := (constant R) ∘ I.W
abbrev turn := constant R I.δ
abbrev forward := I.table.signal (board P Δ) I.vars I.turn (letters R Δ) I.y
abbrev wave (d : Δ) (j : Fin (N+1)) := I.forward (d,j)

def mask (t : ℝ) (e : Hop Δ N) := I.kit.mask (board P Δ) I.W t e

theorem mask_eq (t e) :
    I.table.mask (board P Δ) I.vars t e = constant R (I.mask t e) :=
  (I.kit.map_mask (constant R) _ _ _ _).symm

theorem masked {t e} (h : I.mask t e ≠ 0) :
    (board P Δ).age (src e) = t := by
  by_contra hn
  simp [mask,Kit.mask,hn] at h

theorem masked_tiny (t e) : Tiny L (I.mask t e) (C.amount (dst e)) := by
  unfold mask Kit.mask
  split
  · exact ((I.unit.scale _).mul (I.bill e)).mono (by simp)
  exact Tiny.zero

theorem ample (t e) : Tiny L (I.mask t e) (20*C.U) := by
  apply (I.masked_tiny t e).mono
  rw [amount_dst]
  exact I.wide.long _ _

theorem lower {k : Hop Δ N} {j} (h : I.kit.low (dst k) j ≠ 0) :
    (board P Δ).Colocated (dst k) j ∧
      (dst k = j ∨ ((board P Δ).freq j).lo < (P.band k.1 k.2).hi) := by
  have hs := I.sparse.low _ _ h
  rw [Board.across] at hs
  exact hs

theorem below {k e : Hop Δ N} (h : I.kit.low (dst k) (dst e) ≠ 0) :
    k = e ∨ (P.band e.1 e.2).hi < (P.band k.1 k.2).hi := by
  have hs := (I.lower h).2
  rw [dst_eq,Board.across] at hs
  exact hs

theorem first_hit {k : Hop Δ N} {d} (h : I.kit.low (dst k) (root d) ≠ 0) :
    C.tax d + 10*C.U ≤ C.amount (dst k) := by
  rw [amount_dst]
  apply I.wide.guest d k.1 k.2
  have hh := (I.lower h).2.resolve_left (dst_ne_root k d)
  simpa [Board.freq,root,board] using hh

theorem no_more {k e : Hop Δ N} (h : I.kit.low (dst k) (dst e) ≠ 0) :
    C.amount (dst e) ≤ C.amount (dst k) := by
  rcases I.below h with he|he
  · rw [he]
  rw [amount_dst,amount_dst]
  linarith only [I.wide.rising e.1 k.1 e.2 k.2 he,C.positive]

theorem sufficient {k : Hop Δ N} {j} (h : I.kit.low (dst k) j ≠ 0) :
    C.amount j ≤ C.amount (dst k) := by
  cases j using hop_cases with
  | hr d =>
    rw [amount_root]
    exact (le_add_of_nonneg_right (by linarith [C.positive])).trans (I.first_hit h)
  | hs e => exact I.no_more h

#print axioms sufficient
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
