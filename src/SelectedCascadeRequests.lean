import SelectedCascadeHearing

/-! Requests through the lower profile of an active row are already
    supplied by the unmodified page and noise readings. -/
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

namespace Flight

theorem from_noise (hf : f.Sound) (i) (h : f.level i ≤ f.curve.level i)
    (ht : W.Typed I x) (hx : W.At (up (f.curve.level i)) x) :
    W.Has (L.win I .id 0 (f.low i)) x := by
  apply (World.has_tap.mpr ⟨ht,hx⟩).mono
  apply L.win_le_tap (radial_low hf i)
  exact fun r hr => max_le
    (max_le (hf.valid.level i)
      ((sub_le_self _ (div_nonneg (hf.rank_pos i).le hr.le)).trans h))
    (max_le (hf.valid.level i) (sub_le_iff_le_add.mpr (f.curve.cap_le_line r i)))

theorem from_signal (hf : f.Sound) (i) {b : ℝ} (h : f.level i ≤ b) (hb : 0 ≤ b)
    (ht : W.Typed I x) (hx : W.At (up b) x)
    (hu : L.Val u (f.curve.slope i))
    (hc : W.Has (L.win I .id 0 f.curve.cap) (fun k z => u k * x k z)) :
    W.Has (L.win I .id 0 (f.low i)) x := by
  have htap := World.has_tap.mpr ⟨ht,hx⟩
  have h0 : W.At (up 0) x := hx.cool (by simp [hb])
  have e := L.win_sup (I := I) (S := .id) (radial_start hf i)
    (hf.valid.radial_cap.tilt hu.nonneg)
  apply World.Has.mono _ e.ge
  refine World.has_sup.mpr ⟨htap.mono (L.win_le_tap (radial_start hf i)
    fun r hr => max_le hb ((sub_le_self _ (div_nonneg (hf.rank_pos i).le hr.le)).trans h)), ?_⟩
  rw [← L.win_pull_scale hf.valid.radial_cap hu]
  exact World.has_pull.mpr ⟨World.has_tap.mpr ⟨ht,h0⟩,hc⟩

#print axioms from_signal
end Flight
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
