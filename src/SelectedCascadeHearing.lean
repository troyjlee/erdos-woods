import SelectedCascadeReach
import OAI.NumberTheory.Beal.Sensor.Account
/-! Passing radial readings along an edge. An upper bound on the size of
    the multiplier suffices, including at zero and in the presence of cancellation. -/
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

/-- A multiplier with an exact part and an arbitrary integral part. -/
def Attenuates (L : ScaledModel v κ) (u : ∀ k, L.R k) (d : ℝ) :=
  ∃ w q : ∀ k, L.R k, L.Val w d ∧ ∀ k, u k = q k * w k

theorem transfer {a b : ℝ → ℝ} (ha : Radial 0 a) (hb : Radial 0 b)
    (reach : ∀ r, 0 < r → a r ≤ b r + d/r)
    (hu : Attenuates L u d)
    (hx : W.Has (L.win I .id 0 b) x) :
    W.Has (L.win I .id 0 a) (fun k z => u k * x k z) := by
  obtain ⟨w,q,hw,he⟩ := hu
  have h : W.Has (L.win I .id 0 (fun r => max 0 (a r - d/r))) x :=
    hx.mono (L.win_mono (ha.tilt hw.nonneg) hb (fun r hr =>
      max_le (hb.le hr) (sub_le_iff_le_add.mpr (reach r hr))))
  rw [← ScaledModel.view_full] at h ⊢
  simp only [he, mul_assoc]
  exact L.has_view_const_mul ha q (L.has_view_scale ha hw h)

theorem from_tap {a : ℝ → ℝ} {b : ℝ} (ha : Radial 0 a) (hb : 0 ≤ b)
    (reach : ∀ r, 0 < r → a r ≤ b + d/r)
    (hu : Attenuates L u d) (ht : W.Typed I x) (hx : W.At (up b) x) :
    W.Has (L.win I .id 0 a) (fun k z => u k * x k z) := by
  obtain ⟨w,q,hw,he⟩ := hu
  have h : W.Has (L.win I .id 0 (fun r => max 0 (a r - d/r))) x :=
    (World.has_tap.mpr ⟨ht,hx⟩).mono (L.win_le_tap (ha.tilt hw.nonneg) (fun r hr =>
      max_le hb (sub_le_iff_le_add.mpr (reach r hr))))
  rw [← ScaledModel.view_full] at h ⊢
  simp only [he, mul_assoc]
  exact L.has_view_const_mul ha q (L.has_view_scale ha hw h)

theorem Flight.receive {i j : Fin N} (hf : f.Sound) (hg : g.Sound)
    (reach : f.Reaches i g j d) (hu : Attenuates L u d)
    (hx : W.Has (L.win I .id 0 (g.high j.succ)) x) :
    W.Has (L.win I .id 0 (f.low i.castSucc)) (fun k z => u k * x k z) :=
  transfer (Flight.radial_low hf _) (Flight.radial_high hg _) reach hu hx

theorem Flight.emit (hf : f.Sound)
    (hu : L.Val u (f.edge 0))
    (hx : W.Has (L.win I .id 0 (f.high 0)) x) :
    W.Has (L.win I .id 0 f.curve.full) (fun k z => u k * x k z) := by
  refine transfer hf.valid.radial_full (radial_high hf _) ?_
    ⟨u,fun _ => 1,hu,fun _ => (one_mul _).symm⟩ hx
  intro r hr
  apply sub_le_iff_le_add.mp
  rw [← f.source_zero]
  exact (le_max_right ..).trans (le_max_right ..)

#print axioms Flight.emit
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
