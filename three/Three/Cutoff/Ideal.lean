import Three.Cutoff.SmallWeights
import Three.Levels.Supply
import Three.WeightsLift.Bounds

/-!
# Small-weight ideal bound with distinct height and distance precisions

Specialize P.M70656 to the two-level supply theorem. Closeness still
uses the radius Λ/(512 Q^33), and the height term uses the refined scale at exponent 9.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Cutoff
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {K : w444176 d 2}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}


variable (a : v235887 K dep τ)

theorem ideal (hK : K.w919035) (hs : w554842 K dep τ)
    (h22 : Fintype.card (w036615 dep) ≤ 22) (supply : Levels.Supply K)
    (s t : w036615 dep → ℝ≥0) :
    ∃ y : A.M.F, A.w152852 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.w077889 y ∧
      K.w876224 a.frame (G.wt dep s t) y (K.rowRadius 33) 100 1 ∧
      d.D y ≤ K.w557612 a.w683768 (G.wt dep s t) + K.tight 9 * K.w014017 * K.J ∧
      w225675 y.w219048 ≤ K.Q * K.w014017 ∧
      w620020.w680012 d a.q a.Λ y ≤ 2 * K.tight 9 * K.w014017 * K.J) := by
  by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
  swap
  · exact ⟨0,(w444176.w434151 hK).1,fun ht => absurd ht hst⟩
  have small := (small_weights h22 s t hst).trans (by norm_num : (44:ℝ) ≤ 106)
  have sum := small.trans (le_mul_of_one_le_right (by norm_num) (hK.w429866 22))
  have card := (w525460 hK hs).2.2
  obtain ⟨y,regular,-,extra⟩ := supply a.frame a.w683768 (G.wt dep s t)
    (fun α => ⟨(a.size α).1,w776761.2.1 a.frame a.w683768 0 a.w024166 α⟩)
    (WeightsLift.cards hK h22).2.2 sum
  obtain ⟨hy,ht⟩ := extra small
  have ht := ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hK.tight_lower (by decide : 9 < 10)) hK.w355061.le) hK.w705503.le))
  have frame := (w444176.w977628 (Z':=a.frame) hK 1 a.w024166
    (fun α => (a.size α).2) card).2.1
  have hc : 1 + 1 ≤ K.Q^59 := by
    have := hK.w811410 (by decide : 0 < 59)
    rw [pow_zero,mul_one] at this
    omega
  have norm := (abs_le.mp (hy.w890664 hK frame hy (by decide) (by decide) hc).2.2.1).2
  have range : w982958.w530450 K.level (G.wt dep s t) 0 ≤ 9/10*K.Q*K.w014017 := by
    simpa using (w255425 hK hs 1 s t hst).1
  have hy' : K.w876224 a.frame (((1:ℕ):ℝ≥0) • G.wt dep s t) y
      ((1:ℕ)*K.w717789 33) 10 (K.Q^10) := by
    simpa using hy.mono hK (hK.radius_le 33) (by decide) (hK.w037240 10)
  have slope := a.w464261 1 s t y one_pos hst hy'
  simp only [Nat.cast_one,one_mul] at slope
  have gap : K.rowRadius 33 ≤ K.w014017 :=
    (hK.radius_le 33).trans ((hK.w216088 (Nat.zero_le 33)).trans_eq K.w346492)
  refine ⟨y,hy.1.1,fun _ => ⟨regular,hy,ht,?_,?_⟩⟩
  · nlinarith only [norm,range,gap,hK.w768790,hK.w355061]
  · unfold w620020.w680012
    linarith only [ht,slope]

#print axioms ideal
end ErdosWoods.Three.Cutoff
