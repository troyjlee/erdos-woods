import Three.Residue.OddImage
import Three.Residue.ShiftImage

/-!
# An exact lower order for the interpolating flag

Take the input at the two odd positions of the table and translate
the even probe by that pair. The resulting triangular shear preserves
the background of the apartment. In its residual component it suffices
that the profile on the test does not exceed k γ − μ at each frequency μ.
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
variable {q q₀ : w583508 W (j+1)} {r m : ℝ≥0} {γ γ₀ : ℝ → ℝ≥0}
include h hG

theorem phys_eqv (hx : O.Lift m γ₀ q₀) : Eqv (phys (G:=G) q₀ m) := by
  intro σ E hE
  have joint : w369767 (v908891 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
  have aux : Eqv (fun E => m • G.up (j+1) E) := (O.w099306 h hG m).w228972.eqv
  rw [phys, w497732, hx.w228972.eqv σ _ joint.v206528, aux σ _ joint.snd]
  rfl

theorem assay_good (hq : O.Lift r γ q) (C : Finset (OnePoint (ZMod p)))
    (h₃ : 3 ≤ C.card) (hn : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ C) :
    w762319 (assay (G:=G) q r C) := by
  constructor
  · intro σ E hE
    let E₁ := fun ω => (E ω).1
    let E₂ := fun ω => (E ω).2
    have joint : w369767 (v908891 E₁ E₂) := hE
    have eq := w719615 hq.w228972.eqv (O.w099306 h hG r).w228972.eqv joint σ
    simp only [assay,w862898,show (fun ω => (E ω).1) = E₁ by rfl,show (fun ω => (E ω).2) = E₂ by rfl,eq]
    rfl
  · intro E hE
    have joint : w369767 (v908891 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    simpa only [w903466.v720974,w360789] using (hq.w617778 h hG joint C h₃ hn).2 0

theorem at_table (hx : O.Lift m γ₀ q₀) (hq : O.Lift r γ q) (C : Finset (OnePoint (ZMod p)))
    (cap : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ)
    (hm : m ≤ (C.card : ℝ≥0) * r) (hm₀ : m ≠ 0)
    (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ₀ μ ≤ w991658 C.card γ μ) :
    let E := even (origin p j)
    let F := odd (origin p j)
    phys (G:=G) q₀ m (fun ω => E ω + F ω) ⊞₂ assay (G:=G) q r C F =
      phys (G:=G) q₀ m E ⊞₂ assay (G:=G) q r C F := by
  have hr := (lt_of_lt_of_le (pos_of_ne_zero hm₀) hm).ne'
  obtain ⟨g,a,b,c,d⟩ := shift (p:=p) (j:=j)
  have even₀ : w135277 (v099498 (origin p j) 0) = e p 0 := w688438 0
  have even₁ : w135277 (v099498 g 0) = e p 0 + e p 1 := by
    rw [a,w486378,w688438,w688438]; rfl
  obtain ⟨u₀,v₀⟩ := even_image h hG hx (origin p j) (by rw [even₀]; simp [e])
  obtain ⟨u,v⟩ := even_image h hG hx g (by rw [even₁]; simp [e])
  obtain ⟨w,z⟩ := odd_image h hG hq C cap hr
  have w' := (odd_image h hG hq C cap hr).1
  have oddSame : v821188 W w509575 (origin p j) (pos 1 3 ((C.card : ℝ≥0)*r)) =
      v821188 W w509575 g (pos 1 3 ((C.card : ℝ≥0)*r)) := by
    rw [pos, w115140.w447330 _ (by decide : 1 ≠ 3) hr hr,
      w115140.w447330 _ (by decide : 1 ≠ 3) hr hr, b,d]
    rfl
  have w₁ := w'.congr h hG oddSame
  dsimp only
  rw [← even_add a c]
  apply O.w208921 h hG (keep_mem h hG a b c d hm hm₀ hr u w) (u₀.box h hG w).v509008
  rw [O.w500710 h hG u.v509008 w₁.v509008, O.w500710 h hG u₀.v509008 w.v509008,
    v,v₀,z,even₁,even₀]
  exact absorb_off O.Z hx.w740982 (w144198 hq.w740982 C.card) (w336957 hq.w740982)
    hle (neutral h hG O g 0 2 m) (neutral h hG O _ 0 2 m)
    (neutral h hG O _ 1 3 _) (same_shadow h hG O a b c d hm)

theorem absorb (hx : O.Lift m γ₀ q₀) (hq : O.Lift r γ q) (C : Finset (OnePoint (ZMod p)))
    (h₃ : 3 ≤ C.card) (hn : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ C)
    (cap : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ)
    (hm : m ≤ (C.card : ℝ≥0) * r) (hm₀ : m ≠ 0)
    (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ₀ μ ≤ w991658 C.card γ μ) :
    Le (phys (G:=G) q₀ m) (assay (G:=G) q r C) := by
  intro E F hE
  have uni := unif (origin p j)
  obtain ⟨σ,rfl,rfl⟩ := uni.w058781 hE
  have base := congrArg (σ • ·) (at_table h hG hx hq C cap hm hm₀ hle)
  rw [w497732,w497732 σ (phys (G:=G) q₀ m (even (origin p j))) _,(assay_good h hG hq C h₃ hn).eqv σ _ uni.snd,
    phys_eqv h hG hx σ _ uni.v206528] at base
  refine (congrArg (· ⊞₂ assay (G:=G) q r C _) (phys_eqv h hG hx σ _ (uni.w153800 id).v206528).symm).trans base

end Table
end ErdosWoods.Three.Residue
