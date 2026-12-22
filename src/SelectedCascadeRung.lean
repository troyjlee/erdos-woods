import SelectedCascadeReceipt
/-! Shifted edge weights at the marked and ordinary channels. -/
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

variable {P e} {v : FinPlace K} {n : ℕ} {B : P.Schedule v 0}
  {T c : ℝ} [Fintype D]
open Beam.Links


def rank (B : P.Schedule v 0) (Δ : Finset D) (T : ℝ) :=
  Beam.Links.score (armed Δ) (P.score B.h T B.δ B.β)

def first (B : P.Schedule v 0) (Δ : Finset D) (T c : ℝ) (n : ℕ) : Port P n → ℝ
  | none => -c / n
  | some i => PowerPrice.extend (P.Assign n) (wt (rank B Δ T) n) 0 i

structure Door (B : P.Schedule v 0) (Δ : Finset D) (T c : ℝ) where
  C : Plot B T Δ
  eq : C.W = c+1
  wide : C.Wide
  ok : B.OK T
  pos : 0 ≤ c
  height (d) : 2*c ≤ P.floorScore B.h T d

namespace Door
variable (H : Door B Δ T c)

theorem retained (d : Δ) (j) (a : Option (P.Piece d)) :
    P.score B.h T B.δ B.β d (j,a) =
      P.floorScore B.h T d + (H.C.lead d).f.curve.slope j := by
  rw [(H.C.lead d).curve]
  simp [Mux.score,Mux.Schedule.curve,Mux.curve,Mux.Schedule.γ,H.C.open'.trivial _ d.property,
    H.C.open'.full _ d.property]

theorem head (d : Δ) (a) :
    rank B Δ T d (0,a) = P.floorScore B.h T d + (H.C.lead d).f.edge 0 := by
  simp [rank,Beam.Links.score,armed,d.property,H.retained]

theorem next (d : Δ) (i : Fin N) (a) :
    rank B Δ T d (i.succ,a) = (H.C.lead d).f.edge i.succ := by
  simp [rank,Beam.Links.score,armed,d.property,H.retained]

include H

theorem bound (d : D) (t : P.Term d) : 2*c ≤ rank B Δ T d t := by
  by_cases h : d ∈ Δ
  · let d' : Δ := ⟨d,h⟩
    rcases t with ⟨j,a⟩
    have h₁ := H.wide.long d' j
    have h₂ := H.C.net.allowance
    have h₃ := H.eq
    have h₄ := H.pos
    cases j using Fin.cases with
    | zero =>
      rw [H.head d' a]
      linarith only [h₁,h₂,h₃,h₄,H.height d]
    | succ i =>
      rw [H.next d' i a]
      linarith only [h₁,h₂,h₃,h₄]
  simpa only [rank,Beam.Links.score,armed,decide_eq_true_eq,h,ite_false] using
    (H.height d).trans (H.ok.score_gt d t).le

theorem allows (n : ℕ) : Bank.Allows (first B Δ T c n) where
  debt := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.pos) (by positivity)
  signal d t := by
    simp only [first,PowerPrice.extend,Sum.elim_inl,PowerPrice.wt,←mul_div_assoc,←add_div]
    exact div_nonneg (by linarith only [H.bound d t]) (by positivity)
  mark _ _ := le_rfl

#print axioms allows
end Door
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
