import SelectedCascadePad

/-! Reading another path through a crossing. At large frequencies
the paid probe suffices. For low frequencies the source readings
and the paid probes *one step farther down* already provide the request. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} [L.WindowLaws] {W : World L.series}
    {I : Sector} {x : W.Val L.R}
    {N : ℕ} {f g : Flight N} {d : ℝ} {u : ∀ k, L.R k}


namespace Passage

def Fits (a g : ℝ → ℝ) (t s b : ℝ) :=
  ∀ r, 0 < r → a r ≤ max (g r) (min t (s + b/r))

def Supplied (W : World L.series) (I : Sector) (x : W.Val L.R) (t s b : ℝ) :=
  ∀ a : ℝ → ℝ, Radial 0 a →
    (∀ r, 0 < r → a r ≤ t) → (∀ r, 0 < r → a r ≤ s + b/r) →
    W.Has (L.win I .id 0 a) x

variable {t s b : ℝ} {a g : ℝ → ℝ}

theorem can_pass (ht : 0 ≤ t) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (ha : Radial 0 a) (hg : Radial 0 g)
    (hf : Fits a g t s b) (hx : W.Has (L.win I .id 0 g) x)
    (hy : Supplied W I x t s b) :
    W.Has (L.win I .id 0 a) x := by
  let c (r : ℝ) := min (a r) (min t (s + b/r))
  have hc : Radial 0 c := ha.of_le (ha.measurable.min (measurable_const.min
    (measurable_const.add (measurable_const.div measurable_id'))))
    (fun _ hr => le_min (ha.le hr)
      (le_min ht (add_nonneg hs (div_nonneg hb hr.le)))) (fun _ _ => min_le_left ..)
  have hv := hy c hc (fun _ _ => (min_le_right ..).trans (min_le_left ..))
    (fun _ _ => (min_le_right ..).trans (min_le_right ..))
  apply (World.has_sup.mpr ⟨hx,hv⟩).mono
  rw [L.win_sup hg hc]
  apply L.win_mono ha (hg.sup hc)
  intro r hr
  have h := hf r hr
  unfold c
  grind

theorem pass (ht : 0 ≤ t) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (ha : Radial 0 a) (hg : Radial 0 g)
    (hf : ∀ r, 0 < r → a r ≤ max (g r) (min t (s+b/r)) + d/r)
    (hu : Attenuates L u d)
    (hx : W.Has (L.win I .id 0 g) x)
    (hy : Supplied W I x t s b) :
    W.Has (L.win I .id 0 a) (fun k z => u k * x k z) := by
  obtain ⟨w,q,hw,he⟩ := hu
  have h : W.Has (L.win I .id 0 (fun r => max 0 (a r - d/r))) x :=
    can_pass ht hs hb (ha.tilt hw.nonneg) hg
      (fun r hr => max_le ((hg.le hr).trans (le_max_left ..))
        (sub_le_iff_le_add.mpr (hf r hr))) hx hy
  rw [← ScaledModel.view_full] at h ⊢
  simp only [he, mul_assoc]
  exact L.has_view_const_mul ha q (L.has_view_scale ha hw h)

#print axioms pass
end Passage
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
