import Three.Residue.Accuracy
import Three.Residue.Moments
import Three.Residue.Mean

/-!
# Projection via a finite subgroup and a finite sample

Use the choice and stabilizer lemmas of Project 11, M28058 and
M50577. The exceptional set has the same bound in both regimes,
while the norm error varies with μ.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open Filter Topology MeasureTheory
open w080701.Lift
namespace Window
variable [v080436] {s : Sc} (h : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include h hA

theorem sampling (S : Subgroup w328301) [Finite S] {v : A.M.F} {μ R B W C : ℝ}
    (lo : 2 ≤ W) (hi : W ≤ width s)
    (pay : (samples s : ℝ) * fee s W ≤ C) (hr : R ≤ W)
    (w573381 : IsRat d v R B) (hm : 1 ≤ μ) (hR : μ * R ≤ width s) (hB : B ≤ 2 * s.J ^ 2) :
    ∃ w, IsRat d w (R + 1) (B + C) ∧
      dist w (w123375 S v) ≤ fine μ + dust s ∧
      w953472 (dust s + dust s) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 w) (w123375 S (A.w420401 p.1 v)) ≤ fine μ + dust s := by
  have := Fintype.ofFinite S
  let N := samples s
  have hN : 0 < N := h.count
  have w961853 : w225675 v ≤ R := (w573381.range.w847700 A.mass).1
  have r0 := (w603083 v).trans w961853
  have small := h.trade hm r0 hR
  have fp : 0 ≤ fine μ := by unfold fine; positivity
  obtain ⟨θ, hθ, w948415⟩ := w953472.choice (C₀ := 10) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (w114542 (w341542 θ v) N) (w123375 S v) ^ 24)
    (fun θ p => dist (w114542 (w341542 θ (A.w420401 p.1 v)) N) (w123375 S (A.w420401 p.1 v)) ^ 24)
    (fun _ => by positivity) (fun _ _ => by positivity) (orbit_twentyFour S w961853 hN) h.dust_pos
    (w953472.v586705 le_rfl fun p => orbit_twentyFour S ((w194888 p.1 v).2.trans_le w961853) hN)
  have rat : ∀ i < N, IsRat d (w341542 θ v i) R B := fun i hi => by
    rw [w341542, dite_eq_left hi]
    exact w573381.g hA _
  obtain ⟨w, hw, w305471, w610937⟩ := h.sample hA lo hi pay _ rat hr hB
  refine ⟨w, hw, ?_, (w610937.v873474 w948415).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (w114542 (w341542 θ v) N) (w123375 S v) ≤ fine μ :=
      (pow_le_pow_iff_left₀ dist_nonneg fp (by decide : 24 ≠ 0)).1 (hθ.trans ((le_div_self (by positivity) h.dust_pos h.dust_one).trans small))
    linarith [dist_triangle w (w114542 (w341542 θ v) N) (w123375 S v)]
  · simp only [w298275] at h₁
    have := (pow_le_pow_iff_left₀ dist_nonneg fp (by decide : 24 ≠ 0)).1 (h₂.trans small)
    linarith [dist_triangle (A.w420401 p.1 w) (w114542 (w341542 θ (A.w420401 p.1 v)) N) (w123375 S (A.w420401 p.1 v))]

theorem projectAt (𝒮 : w181769.w889322 A 2 10 s) {Γ : Type}
    (Z : w131897 → Γ) {v : A.M.F} {μ R B W C : ℝ} (w170323 : ∀ p, (𝒮 p).W.M.F)
    (lo : 2 ≤ W) (hi : W ≤ width s)
    (pay : (samples s : ℝ) * fee s W ≤ C) (hr : R ≤ W)
    (w512847 : Loc Z) (w573381 : IsRat d v R B) (hm : 1 ≤ μ) (hl : μ ≤ s.lam)
    (hR : μ * R ≤ width s) (hB : B ≤ 2 * s.J ^ 2) :
    ∃ w, IsRat d w (R + 1) (B + C) ∧ dist w (w831599 Z v) ≤ loss μ ∧
      w953472 (loss s.lam) fun p =>
        dist (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 Z (w170323 p))) ≤
          dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + loss μ := by
  have small := h.dust_loss hm hl
  have bad := h.dust_bad
  have w416359 := h.dust_pos
  obtain ⟨I, hI, hIP⟩ := ((Lift.w933342 w512847 v w416359).and
    (eventually_all.2 fun p => Lift.w933342 w512847 (w170323 p) w416359)).exists
  have := Lift.w107745 Z I
  obtain ⟨w, hw, w305471, w610937⟩ := h.sampling hA (Lift.w790105 Z I) lo hi pay hr w573381 hm hR hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add w305471 hI).trans (by linarith)),
    w610937.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.w099553 (Lift.w790105 Z I) (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p))
  have h₃ := hIP p
  rw [← w379801.w739804, w379801.w623993] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))

theorem project (𝒮 : w181769.w889322 A 2 10 s) {Γ : Type}
    (Z : w131897 → Γ) {v : A.M.F} {μ R B : ℝ} (w170323 : ∀ p, (𝒮 p).W.M.F)
    (w512847 : Loc Z) (w573381 : IsRat d v R B) (hm : 1 ≤ μ) (hl : μ ≤ s.lam)
    (hR : μ * R ≤ shortWidth s) (hB : B ≤ 2 * s.J ^ 2) :
    ∃ w, IsRat d w (R + 1) (B + credit s) ∧ dist w (w831599 Z v) ≤ loss μ ∧
      w953472 (loss s.lam) fun p =>
        dist (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 Z (w170323 p))) ≤
          dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + loss μ := by
  exact h.projectAt hA 𝒮 Z w170323 (h.scale.trans (le_mul_of_one_le_right h.positive.le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one) h.spread_one) |>.trans_eq
      (show s.lam * (v594492 s^12 * spread s) = shortWidth s by unfold shortWidth; ring))) h.short_le
    (by simpa using h.tier_fee (U:=1) zero_le_one)
    ((le_mul_of_one_le_left (w573381.range.v827238 (w280452 A)) hm).trans hR)
    w512847 w573381 hm hl (hR.trans h.short_le) hB

theorem centre (𝒮 : w181769.w889322 A 2 10 s)
    {v : A.M.F} {μ R B : ℝ} (w170323 : ∀ p, (𝒮 p).W.M.F)
    (w573381 : IsRat d v R B)
    (hm : 1 ≤ μ) (hl : μ ≤ s.lam) (hR : μ * R ≤ width s) (hB : B ≤ 2 * s.J ^ 2) :
    w953472 (loss s.lam) fun p =>
      w225675 (w962033 (w170323 p)) ≤
        dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + 2 * loss μ := by
  obtain ⟨w, -, w305471, w610937⟩ := h.projectAt hA 𝒮 (fun _ => ()) w170323
    (h.scale.trans h.wide) le_rfl ((mul_le_mul_of_nonneg_left (h.fee_le le_rfl) (Nat.cast_nonneg _)).trans h.charge_sample)
    ((le_mul_of_one_le_left (w573381.range.v827238 (w280452 A)) hm).trans hR)
    ⟨∅, fun _ _ _ => rfl⟩ w573381 hm hl hR hB
  rw [w487753, (w999140 v).1 (w518011 w573381.mean)] at w305471
  refine w610937.mono le_rfl fun p h => ?_
  rw [w487753] at h
  have := dist_triangle_left ((𝒮 p).v133105 (w962033 (w170323 p))) 0 (A.w420401 p.1 w)
  rw [← w225675, ← w225675, ((𝒮 p).w839020 _).2, (w194888 p.1 w).2, w225675.eq_1 w] at this
  linarith

end Window
end ErdosWoods.Three.Residue
