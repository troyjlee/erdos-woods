import Three.Levels.Lift
import Three.Levels.Accuracy
import Three.Levels.Assemble

/-!
# The residue lift for the three-term bound

This replaces the scale hypothesis of P.M77876 by the direct
comparison from §11 of Hexagon 2612.05329v1. The output comprises
the original level data with additive height cost λ² J / t.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w439130 w439130.E w439130.E.w790156

variable {A : v746865} {d : v622112 A} {J t : ℝ}

/-- General height comparison, isolating the power of t required by
the lift from that required by residue approximation. -/
theorem construct {n b C : ℕ} {c₀ : ℝ} (hc : d.w339979 c₀)
    (hs : Scales n b C c₀ J t)
    (hr : w181769.SingleResidues d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n 10 2 (b+1) C J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(n:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d n, Budget S b J t ∧ S.sizes = 𝔖 ∧ S.w888671 = c₀ := by
  have ht : 20 ≤ t := by linarith only [hs.w959163.2.1, Nat.cast_nonneg (α:=ℝ) n]
  have range := (pow_le_pow_right₀ (show 1 ≤ t by linarith)
    (show b+1 ≤ 2*b+18 by omega)).trans hs.w845750
  obtain ⟨ζ,ζ',hζ,hζ'⟩ := w439130.E.w790156.Single.selectBand (b:=b)
    (by linarith only [hs.w376248]) (by linarith) range (by linarith only [hs.w310904]) hr
  obtain ⟨S,num,sizes,hc₀,-⟩ := supply (w403962.w017515 w403962.w071703)
    lift (accuracy w403962.w829716) counted covariance
    ⟨b,C,c₀,J,t,hc,hs,ζ,ζ',hζ,hζ'⟩ 𝔖 h𝔖 card
  exact ⟨S,num,sizes,hc₀⟩

theorem scalesSonata (r : Residue.Scaled J t) : Scales 2 40 137 2000 J t := by
  have hs := r.base
  have ht : 2000 ≤ t := le_trans (by norm_num) hs.huge
  refine ⟨hs.logJ, by linarith only [ht,hs.tJ], by decide, ?_, ?_,
    (pow_le_pow_right₀ hs.one (by decide : 2*40+18 ≤ 99)).trans hs.height⟩
  · push_cast
    exact ⟨by linarith,by linarith,ht.trans (le_self_pow₀ hs.one (by decide))⟩
  · calc
      _ = t ^ 40 * (t ^ 99 * (32 * 10^119 * (2 * Real.log J + 4)^36)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r.allowance (pow_nonneg hs.pos.le _)

theorem levelsSonata (hc : d.w339979 2000) (r : Residue.Scaled J t) (hr : Residue.SoloLevel d 41 137 J t)
    (𝔖 : Finset ℝ) (h𝔖 : ∀ z ∈ 𝔖, t^2 ≤ z ∧ z ≤ 2*J)
    (card : 100*(2:ℝ)*𝔖.card ≤ t^3) :
    ∃ S : w403962.w361980 d 2, Budget S 40 J t ∧ S.sizes = 𝔖 ∧ S.w888671 = 2000 :=
  construct hc (scalesSonata r) hr 𝔖 h𝔖 (by simpa using card)

#print axioms levelsSonata
end ErdosWoods.Three.Levels
