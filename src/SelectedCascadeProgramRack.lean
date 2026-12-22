import SelectedCascadeProgramSpur
/-! A triangular mixing of the frozen rows gives the final marked readings. -/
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

variable (hs : Tiny L I.δ (1-C.W))

def row_scale (L : ScaledModel v κ) (W : ℝ) := (peg L W).choose
theorem scaled (L : ScaledModel v κ) (W : ℝ) : Peg L (row_scale L W) W := (peg L W).choose_spec

def rack (hs : Tiny L I.δ (1-C.W)) : C.Rack R where
  z := I.wave
  train := I.train
  row d := amplify L (row_scale L C.W) (I.row d)
  cover := I.wide.cover
  decomp d := by
    obtain ⟨b,hb,he⟩ := I.bill_row hs d (scaled _ _)
    exact ⟨_,b,scaled _ _,hb,he⟩

def emitted (u : Scalars L) (d : Δ) :=
  constant R (u * (I.W (root d) / R.gauge d)) *
    ∑ e, I.table.top I.turn d e * I.row e

theorem scale (u : Scalars L) (d : Δ) :
    constant R (R.gauge d) * I.emitted u d =
      constant R u * I.table.output (board P Δ) I.vars I.turn (letters R Δ) I.y d := by
  change _ = constant R u * (constant R (I.W (root d)) * _)
  rw [emitted,←mul_assoc,←map_mul,mul_left_comm]
  have hz (q : Scalars L) : (R.gauge d) * (q / R.gauge d) = q := by
    ext m
    rw [Pi.mul_apply,Pi.div_apply,mul_comm,div_mul_cancel₀ _ (R.gauge_ne _ _)]
  rw [hz,map_mul,mul_assoc]
  rfl

theorem relay_head {u : Scalars L} (hu : Tiny L u 0) (d : Δ) :
    (I.rack hs).Spout d (I.emitted u d) := by
  rw [emitted,mul_sum]
  apply Rack.Spout.sum
  intro e _
  let a := row_scale L C.W
  have ht := scaled L C.W
  have hrow : I.row e = constant R a⁻¹ * (I.rack hs).row e :=
    (ht.cancel (I.row e)).symm
  have hv : Tiny L (u * (I.W (root d) / R.gauge d)) ((C.lead d).f.edge 0) :=
    (hu.mul (I.rootFee d)).mono (by simp)
  have hb : 0 < (C.lead d).f.edge 0 - C.W - C.W := by
    have h' := I.wide.long d 0
    linarith only [h',C.reserve,C.positive]
  rw [hrow,Kit.top]
  split
  · next h =>
    subst e
    rw [one_mul,← mul_assoc,← map_mul]
    exact Rack.Spout.self (by linarith [C.hw] : 0 < (C.lead d).f.edge 0-C.W)
      ((hv.mul ht.inv.tiny).mono (by linarith)) le_rfl
  next h =>
    change (I.rack hs).Spout d (constant R _ *
      (constant R I.δ * (constant R (I.kit.front d) *
        constant R (I.kit.low (root d) (root e))) * (constant R _ * _)))
    by_cases hl : I.kit.low (root d) (root e) = 0
    · simp only [hl,map_zero,zero_mul,mul_zero]; exact .zero
    obtain ⟨hv₁,hv₂⟩ := I.sparse.low _ _ hl
    have hh := hv₂.resolve_left fun he => h (congrArg Prod.fst he)
    simp only [←mul_assoc,←map_mul]
    refine Rack.Spout.side hv₁.tag.symm ?_ hb ?_
    · simpa [Board.freq,board,root] using hh
    exact ((((hv.mul I.cost).mul (I.unit.front _)).mul
      (I.unit.low _ _)).mul ht.inv.tiny).mono (by linarith)

#print axioms relay_head
end Installed
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
