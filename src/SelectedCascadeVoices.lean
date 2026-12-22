import SelectedCascadeMate
/-! Two local streams in the cold system. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}


open Tape
variable [Fintype J] [Fintype D] {P e} {S : Gauss.System e} {Z : Zoom S}
  {v : FinPlace K} {B : P.Schedule v 0} {T : ℝ}

namespace Chart
variable (M : Chart Z B T)

omit [Fintype J] [Fintype D] in
theorem literal (d : D) (j : Fin (N+1)) (m : Z.I) (x : P.Assign (Z.b m)) :
    S.arena.emb (tap P e d j x) = Tape.input M.run d j m x := by
  rw [tap,map_add]
  cases j using Fin.lastCases with
  | last =>
    simp only [Mux.carrier,ite_true,Fin.lastCases_last,map_zero,zero_add,Tape.tail]
    rfl
  | cast i =>
    simp only [Mux.carrier,ite_true,Fin.lastCases_castSucc,Tape.basic]
    rfl

def reflection (f : Gal(K/ℚ)) (j : Point Δ N) : Batch M.run :=
  fun _ x => S.arena.emb (mate P e f j.1 j.2 x)

theorem reflected (f : Gal(K/ℚ)) (Δ : Finset D) :
    Plot.Base M.run Δ (M.reflection f) := by
  constructor
  · intro i
    refine ⟨fun _ x y => S.arena.emb
      (e (f ((P.win i.1).x x)) + (Seed.value F y)⁻¹),?_⟩
    intro m x
    simp only [reflection,mate,src,Mux.carrier,ite_true,Fin.lastCases_castSucc]
    rfl
  intro i
  constructor
  · intro m x
    have h := (mate_integral P e f i.1 i.2.castSucc x).map S.arena.emb.toIntAlgHom
    exact ((Z.coldLab v).lab m).mem_O_of_isIntegral h
  intro k x y h
  have hs := (P.win i.1).typed (h.1 (P.page i.1 i.2))
  have ht := h.2 ⟨i.1,i.2.castSucc,P.core i.1⟩ (P.win i.1).cut.le
  simp only [reflection,mate,src,Mux.carrier,ite_true,Fin.lastCases_castSucc,hs,ht]
  rfl

#print axioms reflected
end Chart
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
