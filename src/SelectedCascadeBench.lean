import SelectedCascadeCarriers

/-!
# The unmodified finite comparison for folded sensors

The passage to the cold and warm models follows OpenAI's
`WindowProtocol.Main`, using `SensorFormula` with the noise variables
specialized to the carrier variables on the coupled channels.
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

variable {v : FinPlace K} {κ : ℝ}

def probe (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)
    (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  mk L.u fun j => (build P act e T (b j)).bid a (L.lab j).toPriceAt
    (PowerPrice.wt (P.score 1 T 0 0) (L.b j))

def bench (v : FinPlace K) (T : ℝ) : Asymptotic Z.U :=
  P.baseline 1 T (Z.coldLab v) (fun k => Z.b k)

theorem near (hf : SensorFormula) (e : K →+* F) (v : FinPlace K) (κ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (L : ScaledModel v κ) (b : L.I → ℝ),
      (∃ g > 0, ∀ k, L.b k = g * b k) →
      ∀ a : Arena F L.B, a.emb.comp e = L.emb →
        (∀ k, a.Generic (L.lab k).toPriceAt) →
        Near (probe P act e L a b T - P.baseline 1 T L b)
          (P.cost L 0 - P.correction v κ 0) ε := by
  filter_upwards [(hf P).1 v κ one_pos 0 0 hε] with T ht
  intro L b hb a he ha
  unfold probe build
  simp_rw [PowerPrice.Rig.bid_eq _ (ha _),Beam.Fold.cost]
  refine ht true L b hb e a.emb he
    (fun k i t => PowerPrice.vars (P.Assign (b k)) a
      (PowerPrice.wt (P.score 1 T 0 0) (L.b k)) i (pick P act i t)) ?_
  intro k i t
  rw [PowerPrice.av_vars (ha k),PowerPrice.wt,score]

theorem ice (hf : SensorFormula) (hs : S.Valid) (v : FinPlace K) :
    Tracks (fun T => frozen Z (fun n => build P act e T n) (P.score 1 T 0 0)
      - bench Z P v T) (P.cost (Z.coldLab v) 0) := by
  intro ε hε
  filter_upwards [near P act hf e v 0 hε] with T ht
  rw [frozen_eq _ _ _ hs v]
  have h := ht (Z.coldLab v) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.cold v k))
  simp only [show P.correction v 0 0 = 0 by simp [Mux.correction],sub_zero] at h
  exact h

variable [UnivBose]

omit [Finite X] [Nonempty X] in
theorem bench_warm (hs : S.Valid) (v₀ : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    bench Z P v₀ T = P.baseline 1 T (Z.thermalLab hk z) (fun k => Z.b k) := by
  change Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.coldLab v₀).lab k).μ I (Z.b k))) =
    Asymptotic.mk Z.U (fun k =>
      P.baseCost 1 T (Z.b k) (fun I => ((Z.thermalLab hk z).lab k).μ I (Z.b k)))
  apply congrArg
  funext k
  have he := UnivBose.μ_eq hs (Z.t_pos k) (div_pos hk (Z.b_pos_real k))
    (Z.cold v₀ k) (Z.pr z k)
    ((Z.coldLab v₀).lab k) ((Z.thermalLab hk z).lab k) rfl rfl
  erw [he]
  rfl

theorem melt (hf : SensorFormula) (hs : S.Valid) (v₀ v : FinPlace K)
    (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z : Z.Z v κ,
      Near (warm Z (fun n => build P act e T n) (P.score 1 T 0 0) z - bench Z P v₀ T)
        (P.cost (Z.thermalLab hk z) 0 - P.dues κ v) ε := by
  filter_upwards [near P act hf e v κ hε] with T ht
  intro z
  have hc : P.correction v κ 0 = P.dues κ v := by
    simp [Mux.correction, Mux.dues, Win.slope]
  rw [← hc, bench_warm Z P hs v₀ hk z]
  exact ht (Z.thermalLab hk z) (fun k => Z.b k)
    ⟨1, one_pos, fun _ => (one_mul _).symm⟩ S.arena rfl (fun k => S.generic_lab (Z.pr z k))

#print axioms melt
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
