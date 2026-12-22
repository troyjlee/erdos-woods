import SelectedCascadeCrossing
/-! Certification of all the interpolated column signals. -/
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

theorem reflection (e k : Hop Δ N) :
    C.Fragment R I.wave e.1 e.2
      (I.turn * (I.table.up (src e) (src k) * I.table.mask (board P Δ) I.vars
        ((board P Δ).age (src e)) k) *
        I.table.reflect (board P Δ) I.vars (letters R Δ) I.y I.forward
          ((board P Δ).age (src e)) (dst k)) := by
  rw [I.mask_eq]
  change C.Fragment _ _ _ _ (constant R I.δ * (constant R (I.kit.up (src e) (src k)) *
    constant R (I.mask _ k)) * _)
  by_cases hu : I.kit.up (src e) (src k) = 0
  · simp only [hu,map_zero,zero_mul,mul_zero]; exact .zero
  simp only [←map_mul]
  have hs : (board P Δ).tag (dst k) = P.sector e.1 := (I.sparse.up _ _ hu).1.tag.symm
  apply I.reflect (I.live e) hs
  have he : C.amount (dst e) ≤ C.amount (dst k) := by
    rcases I.upper hu with h|h
    · rw [h]
    rw [amount_dst,amount_dst]
    linarith only [I.wide.rising e.1 k.1 e.2 k.2 h,C.positive]
  exact (I.cost.mul ((I.unit.up _ _).mul (I.masked_tiny _ _))).mono
    (by rw [debit]; linarith only [he])

theorem tail (d : Δ) :
    I.wave d (Fin.last N) = Tape.input R d (Fin.last N) := by
  have h (k : Hop Δ N) : I.table.up (tip d) (src k) = 0 := by
    by_contra hh
    exact (I.sparse.map (constant R)).ordered.top (tip d) k hh rfl
  change I.forward (tip d) = letters R Δ (tip d)
  rw [forward,Kit.fixed (I.sparse.map (constant R)).ordered,Kit.advance]
  simp only [Kit.line,(src_ne_tip _ _).symm,false_and,↓reduceIte,h,zero_mul,mul_zero,
    sum_const_zero,add_zero]

theorem train : C.Train R I.wave := by
  refine ⟨I.tail,?_⟩
  intro d i
  let e : Hop Δ N := (d,i)
  change ∃ a, C.Fragment R I.wave d i a ∧ I.forward (src e) = letters R Δ (src e) + a
  rw [forward,Kit.fixed (I.sparse.map (constant R)).ordered,Kit.advance]
  refine ⟨_,.add (.sum fun k _ => .sum fun j _ => I.straight e k j)
    (.sum fun k _ => I.reflection e k),rfl⟩

#print axioms train
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
