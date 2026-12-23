import Three.Residue.EvenImage

/-!
# Interpolating on the odd pair

Transfer the output and its two residual profiles into the independent
four-coordinate basis. The computation uses the exact formula of
Project 11 for the interpolation of a lifted profile.
-/

open Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w159237 w439512
variable {p : ℕ} [Fact p.Prime]

namespace Table
variable {W : w630197 p} [W.IsDense] {j : ℕ} {D : v873289 W}
  {η l : ℝ} {G : w583508 W j} {O : w787681 D η l G}
  (h : w080701.w478944 p η l) (hG : w767388 D η l j G)

abbrev assay {G : w583508 W j} (q : w583508 W (j+1)) (c : ℝ≥0)
    (C : Finset (OnePoint (ZMod p)))
    (A : w131897 → ZMod (p ^ (j+1)) × ZMod (p ^ (j+1))) :=
  v812354 p C (w501155 q (fun E => c • G.up (j+1) E) (fun ω => (A ω).1) (fun ω => (A ω).2))
    (0 : ZMod p)

variable {q : w583508 W (j+1)} {r : ℝ≥0} {γ : ℝ → ℝ≥0}
  (hq : O.Lift r γ q) (C : Finset (OnePoint (ZMod p)))
include h hG hq

theorem odd_image (cap : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ)
    (hr : (C.card : ℝ≥0) * r ≠ 0) :
    w160238 G (origin p j) (pos 1 3 ((C.card : ℝ≥0) * r)) (assay (G:=G) q r C (odd (origin p j))) ∧
    O.w779923 (assay (G:=G) q r C (odd (origin p j))) =
      (O.Z.F (w991658 C.card γ) (e p 1) ⊞₂ O.Z.F (w942415 γ) (e p 3)) ⊞₂
      ((C.card : ℝ≥0) * r) • castPair O (origin p j) 1 3 := by
  have li : LinearIndependent (ZMod p) ![w135277 (v663444 1 : w617383 p j),
      w135277 (v663444 3 : w617383 p j)] := by
    rw [w688438,w688438]
    exact LinearIndependent.pair_iff.2 fun s t e =>
      ⟨by simpa using congrArg (· 1) e, by simpa using congrArg (· 3) e⟩
  obtain ⟨g,h₀,h₁⟩ := w787784 li
  have e₀ : w864189 (v099498 g 0) = label (origin p j) 1 := congrArg w864189 h₀
  have e₁ : w864189 (v099498 g 1) = label (origin p j) 3 := congrArg w864189 h₁
  let sample := w181664 q (fun E => r • G.up (j+1) E) g
  have eq : assay (G:=G) q r C (odd (origin p j)) =
      v812354 p C sample (0 : ZMod p) := by
    simp only [assay, sample, w181664, e₀, e₁]
  rw [eq]
  constructor
  · have mem : ∀ s ∈ C, w160238 G g (pos 0 1 r) (sample s) :=
      fun s _ => (hq.w246715 h hG g s).1
    have v := w160238.v892529 h hG C mem (0 : ZMod p)
    have sum : (∑ _s ∈ C, pos 0 1 r) = pos 0 1 ((C.card : ℝ≥0) * r) := by
      simp [pos, Finset.sum_const, Finsupp.smul_single, nsmul_eq_mul]
    rw [sum] at v
    exact v.congr h hG (by
      rw [pos, pos, w439512.w447330, w115140.w447330 _ (by decide : 1 ≠ 3) hr hr, e₀, e₁])
  · refine (w957228 h hG hq g C (0 : ZMod p)).2.trans ?_
    have e : w344779 O γ g C (0 : ZMod p) =
        O.Z.F (w991658 C.card γ) (e p 1) ⊞₂ O.Z.F (w942415 γ) (e p 3) := by
      refine (O.Z.w224904 (w618105 g) hq.w740982 C cap
        (show ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty from OnePoint.coe_ne_infty _)).trans ?_
      simp only [w990774, h₀, h₁, w688438, zero_smul, add_zero]
      rfl
    rw [e, V', h₀, h₁]
    rfl

end Table
end ErdosWoods.Three.Residue
