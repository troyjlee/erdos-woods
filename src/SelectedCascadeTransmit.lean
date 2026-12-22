import SelectedCascadeBench

/-!
# Joint sensor charges imply the multiplexed comparison

The penalty limit is taken after the joint empirical estimate. Its
exponentially small remainder is uniform over all embedding choices.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss Filter Topology Asymptotic PowerPrice Sensor

namespace Carriers
variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {e : K →+* F} {S : Gauss.System e} (Z : Zoom S)
  [Finite X] [Nonempty X] {A : Env X} [Fintype J] [Fintype D] {N : ℕ}
  (P : Mux K A J D N) (act : D → Bool)

variable {κ : ℝ} [Costs] [Degree.PenaltyTheory] [UnivBose]
    [Algebra.IsAlgebraic ℚ F]

def meanDues (V : Finset (FinPlace K)) (κ : ℝ) :=
  ∑ v ∈ V, v.place.weight * P.dues κ v

def admissible (hk : 0 < κ) (α c : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ T in atTop,
    Beam.Landing Z (fun n => build P act e T n) (P.score 1 T 0 0)
      P.weight α hk (c + ε)

theorem net (hf : SensorFormula) (hs : Core S)
    (v₀ : FinPlace K) (V : Finset (FinPlace K)) (hk : 0 < κ)
    {α c : ℝ} (h : admissible Z P act hk α c) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) + meanDues P V κ ≤
      c + κ * ∑ i, P.weight i * PowerPrice.lossRate α := by
  let g : ∀ v, Z.Z v κ → ℝ := fun v z =>
    P.cost (Z.coldLab v₀) 0 - P.cost (Z.thermalLab hk z) 0 + P.dues κ v
  have hb (v) : Mean.Bdd (g v) := by
    obtain ⟨M,hm⟩ := (hf P).2 v κ 0
    exact ((Mean.Bdd.const _).sub ⟨M, fun _ => hm _⟩).add (.const _)
  suffices (∑ v ∈ V, v.place.weight * Z.mean v κ (g v)) ≤
      c + κ * ∑ i, P.weight i * PowerPrice.lossRate α by
    simpa only [meanDues,g,Mean.add,Mean.sub,Mean.const,mul_add,sum_add_distrib] using this
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) :=
    by fun_prop
  have hr : Continuous (fun ε : ℝ => c + ε + κ * ∑ i, P.weight i * PowerPrice.lossRate α) :=
    by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero,add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T,hp,ha,hc,hw⟩ := ((payable Z P act v₀ (valid hs)).and ((h ε hε).and
    ((ice Z P act hf (valid hs) v₀ _ (half_pos hε)).and (V.eventually_all.mpr
      (fun v _ => melt Z P act hf (valid hs) v₀ v hk (half_pos hε)))))).exists
  have hm (v) (hv : v ∈ V) (z : Z.Z v κ) :=
    hc.diff (hw v hv z)
  have hh := Beam.passage Z _ _ hs hp hk ha
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop) V (fun v z => g v z - ε)
    (fun v _ => (hb v).sub (.const ε)) (fun v hv z => by
      unfold g
      rw [sub_add]
      exact (hm v hv z).lower)
  simpa only [Mean.sub, Mean.const] using hh

#print axioms net
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
