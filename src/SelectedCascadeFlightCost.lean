import SelectedCascadeFlight
import OAI.NumberTheory.Beal.Sensor.Measure

/-!
# Paying for all shifts in a column

This is a bound by the original capacity before subtracting the
nominal baseline. The coefficient shifts are included in the curve.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Profile Sensor ProbeCalculus MeasureTheory Asymptotic
namespace Ledger.Flight

variable {N : ℕ} {f : Flight N}
  {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  (L : ScaledModel v κ) (I : Sector)
  [Bose] [L.WindowLaws]

theorem charge (hf : f.Sound) :
    ∑ i, (L.win I .id 0 (f.high i)).defect (L.win I .id 0 (f.low i)) ≤
      toll L I f.curve.resid := by
  have hd (i) : (L.win I .id 0 (f.high i)).defect (L.win I .id 0 (f.low i)) =
      toll L I (fun r => f.high i r - f.low i r) := by
    have hl := radial_low hf i
    have hh := radial_high hf i
    rw [Probe.defect_of_ge (L.win_mono hl hh (fun r _ => le_max_left ..)),
      len_win _ _ hh,len_win _ _ hl,toll_sub _ _ hh hl]
  simp only [hd,toll]
  rw [← mk_sum]
  apply monotone_mk
  intro k
  dsimp only
  have hv i : Integrable (fun r => f.high i r - f.low i r)
      ((L.lab k.1).μ I (L.b k.1)) := (integral_ready (L.lab k.1) I (L.b k.1) (radial_high hf i)).sub
    (integral_ready (L.lab k.1) I (L.b k.1) (radial_low hf i))
  rw [← integral_finsetSum _ (fun i _ => hv i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _ => hv i))
    (integral_ready _ _ _ hf.valid.radial_resid)
    ((μ_ae_pos _ _ _).mono (fun _ hr => budget hf hr))

#print axioms charge
end Ledger.Flight
end ErdosWoods.Comparison.Orders.Cascade
