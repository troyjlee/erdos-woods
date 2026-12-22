import SelectedCascadePass

/-! A path already on its way when a new path begins has enough
    room to be used in the initial change of basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}

namespace Pad

variable {d e : D} (H : Pad S T d) (G : Pad S T e)

theorem switch (i : Fin N) {B b M : ℝ} {j : Fin (N+1)}
    (hj : i.succ = j)
    (hB : ∀ r, 0 < r → H.f.low 0 r ≤ H.f.level 0 + B/r)
    (he : H.f.level 0 = G.f.level j)
    (h₀ : 0 ≤ H.f.level 0)
    (h₁ : G.f.level j ≤ G.f.level i.castSucc)
    (h₂ : ∀ r, 0 < r → r ≤ M → H.f.curve.full r = 0)
    (h₃ : ∀ r, 0 < r → r ≤ M → H.f.level 0 ≤ G.f.level j - S.h * T + b/r)
    (h₄ : G.f.edge j + G.f.rank i.castSucc + B + H.w ≤
      (G.f.level i.castSucc - G.f.level j) * M) :
    Passage.Fits H.initial (G.high j) (G.f.level j) (G.f.level j - S.h*T) b := by
  subst j
  intro r hr
  rcases le_total r M with hm|hm
  · have hc : H.f.curve.cap r ≤ 0 :=
      (H.f.curve.cap_le_full r).trans_eq (h₂ r hr hm)
    apply le_max_of_le_right
    have h : H.initial r ≤ H.f.level 0 := by
      unfold initial
      have hrk := div_nonneg (sub_nonneg.mpr H.spare.le) hr.le
      have he₀ := div_nonneg (sub_nonneg.mpr H.small) hr.le
      grind
    exact le_min (h.trans_eq he) (h.trans (h₃ r hr hm))
  · apply le_max_of_le_left
    rw [high_succ]
    have hh := (div_le_iff₀ hr).mpr
      (h₄.trans (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h₁)))
    rw [add_div,add_div,add_div] at hh
    linarith only [G.f.high_start i r,he,hh,H.raised hr,hB r hr]

theorem root_send (r : ℝ) (hr : 0 < r) {d : ℝ} (hd : 0 ≤ d)
    (hle : H.f.curve.H = G.f.curve.H)
    (he : G.f.curve.Q + G.f.edge 0 - G.w ≤ H.f.curve.Q + d) :
    H.f.curve.full r ≤ G.finalReq r + d/r := by
  have hn := G.radial_final.le hr
  rw [Sensor.Curve.full]
  apply max_le (add_nonneg hn (div_nonneg hd hr.le))
  have h : G.f.curve.H - G.f.curve.Q/r - (G.f.edge 0 - G.w)/r ≤ G.finalReq r :=
    (sub_le_sub_right (le_max_right ..) _).trans ((le_max_right ..).trans (le_max_right ..))
  have hh := div_le_div_of_nonneg_right he hr.le
  rw [sub_div,add_div,add_div] at hh
  rw [sub_div] at h
  linarith only [hh,h,hle]

#print axioms switch
end Pad
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
