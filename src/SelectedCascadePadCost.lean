import SelectedCascadePad
import OAI.NumberTheory.Beal.Sensor.Measure
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}


namespace Pad
open MeasureTheory Asymptotic
variable (L : ScaledModel v κ) (I : Sector)
  [Bose] [L.WindowLaws] {d : D} (H : Pad S T d)
theorem charge :
    ∑ i, (L.win I .id 0 (H.high i)).defect (L.win I .id 0 (H.low i)) ≤
      toll L I H.f.curve.resid := by
  have hd (i) : (L.win I .id 0 (H.high i)).defect (L.win I .id 0 (H.low i)) =
      toll L I (fun r => H.high i r - H.low i r) := by
    have hl := H.lower i
    have hh := H.upper i
    rw [Probe.defect_of_ge (L.win_mono hl hh (fun r _ => H.ordered i r)),
      len_win _ _ hh,len_win _ _ hl,toll_sub _ _ hh hl]
  simp only [hd,toll]
  rw [← mk_sum]
  apply monotone_mk
  intro k
  dsimp only
  have hv i : Integrable (fun r => H.high i r - H.low i r)
      ((L.lab k.1).μ I (L.b k.1)) := (integral_ready (L.lab k.1) I (L.b k.1) (H.upper i)).sub
    (integral_ready (L.lab k.1) I (L.b k.1) (H.lower i))
  rw [← integral_finsetSum _ (fun i _ => hv i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _ => hv i))
    (integral_ready _ _ _ H.ok.valid.radial_resid)
    ((μ_ae_pos _ _ _).mono (fun _ hr =>
      (sum_le_sum (fun i _ => H.paid i hr)).trans (Flight.budget H.ok hr)))

#print axioms charge
end Pad
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
