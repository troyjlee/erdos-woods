import SelectedCascadeSequence
/-! Auxiliary query for a path whose first row occurs on an intermediate page. -/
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
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}
namespace Plot
open Tape


variable {C : Plot S T Δ} {z : Wave R Δ} {d e : Δ} {i : Fin N}
  {V : World L.series} {x : V.Val R.Data}

def edgeLevel (C : Plot S T Δ) (t : ℝ) := (t+1)*(S.h*T) - C.F
def bell (C : Plot S T Δ) (t : ℝ) (r : ℝ) := max 0 (C.edgeLevel t - C.U/r)

omit [Finite X] [Nonempty X] [Fintype J] in
theorem bell_radial (C : Plot S T Δ) (t) : Radial 0 (C.bell t) :=
  Radial.hinge _ _ (by linarith [C.hw,C.reserve])

def Notice (C : Plot S T Δ) (R : S.Run T L) (z : Wave R Δ)
    (V : World L.series) (x : V.Val R.Data) (e : Δ) :=
  ∃ q, Peg L q (C.tax e) ∧
    Heard R.env V x (P.sector e) (C.bell (P.start e)) (amplify L q (z e 0))

omit [Nonempty X] in
theorem Notice.telegraph [L.WindowLaws] (hn : C.Notice R z V x e)
    {f : ℝ → ℝ} (hf : Radial 0 f) {q}
    (hu : Tiny L q (C.tax e+4*C.U))
    (ht : ∀ r, 0 < r → f r ≤ C.edgeLevel (P.start e) + C.U/r) :
    Heard R.env V x (P.sector e) f (amplify L q (z e 0)) := by

  obtain ⟨c,hc,hz⟩ := hn
  rw [← hc.cancel (z e 0),←amplify_mul]
  have hq : Tiny L (q*c⁻¹) (4*C.U) :=
    (hu.mul hc.inv.tiny).mono (by linarith)
  refine Heard.along hq (by linarith [C.reserve,C.hw]) hf (C.bell_radial _) ?_ hz
  intro r hr
  have hr' : 0 < C.U/r := div_pos (by linarith [C.hw,C.reserve]) hr
  have hb : C.edgeLevel (P.start e) - C.U/r ≤ C.bell (P.start e) r := le_max_right ..
  rw [mul_div_assoc]
  linarith [ht r hr]

omit [Finite X] [Nonempty X] [Fintype J] in
theorem edgeLevel_eq (C : Plot S T Δ) {e d : Δ} {j : Fin (N+1)}
    (h : step P d j = P.start e + 1) :
    C.edgeLevel (P.start e) = (C.lead d).f.level j := by
  change C.edgeLevel _ = (flow S C.W C.F T d).level _
  rw [level,h]
  rfl

#print axioms Notice.telegraph
end Plot
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
