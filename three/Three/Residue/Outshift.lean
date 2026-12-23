import P.M35046

/-!
# Removing the off-axis packet

The interpolation of a shear has two residual profiles in addition to
its orthogonal part. The coefficient left in the first direction absorbs
the translated test. The second direction is orthogonal to this operation.
-/

open Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w159237 w151609 w439512
variable {p : ℕ} [Fact p.Prime]

section
variable {M : w322504.{0} (w702044 p)} (B : w052702 p M)
  {γ γ' δ : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') (hδ : w485894 p δ)

include hγ hγ' hδ
private theorem unpack {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ)
    (hd : d 0 ≠ 0) (hd' : φ d = 0) (h₁ : φ (e p 1) ≠ 0) (hd3 : d 3 = 0)
    {x y : M.F} (hx : B.w543273 x) (hy : B.w543273 y) :
    (B.F γ d ⊞₂ x) ⊞₂ ((B.F γ' (e p 1) ⊞₂ B.F δ (e p 3)) ⊞₂ y) =
      ((x ⊞₂ y) ⊞₂ (B.F γ d ⊞₂ B.F γ' (e p 1))) ⊞₂ B.F δ (e p 3) := by
  have h₃ := w115140.w823771 (p := p) 3
  have key : (Finsupp.lapply 3 : w042895 p) (e p 3) ≠ (0 : ZMod p) := by simp [e]
  have good := B.w224517 hδ h₃ key
  have yes : ∀ z, B.w543273 z → w903466.w478944 (B.F δ (e p 3)) (B.H δ (Finsupp.lapply 3)) z :=
    fun z hz => (good.w584887 z).1 ((hz.w740982 hδ).2.2 _ _ h₃ key)
  have fit : ∀ {a : v954643 p} {g}, w485894 p g → a ≠ 0 → a 3 = 0 →
      w903466.w478944 (B.F δ (e p 3)) (B.H δ (Finsupp.lapply 3)) (B.F g a) := by
    intro a g hg ha ha3
    have ok : (Finsupp.lapply 3 : w042895 p) a = (0 : ZMod p) := ha3
    rw [w903466.w478944, B.w219161 hg hδ (w115140.w570056 ha ok key), B.w620473 hg hδ h₃ ha ok, add_zero]
  have u := fit hγ (a := d) (by rintro rfl; simp at hd) hd3
  have v := fit hγ' (a := e p 1) (by simp [e]) (by simp [e])
  have combine := w115140.w154686 B hγ hγ' (w115140.w823771 0) hφ
    (d := d) (d' := e p 1) hd h₁ hd' hx hy
  rw [w661912 _ x, w661912 _ y, ← w903466.w478944.v084743 good (yes y hy) v,
    ← w903466.w478944.v084743 good (.box good (yes x hx) u) (.box good (yes y hy) v), combine]

theorem absorb_off (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ)
    {x y z : M.F} (hx : B.w543273 x) (hy : B.w543273 y) (hz : B.w543273 z)
    (he : x ⊞₂ z = y ⊞₂ z) :
    (B.F γ (e p 0 + e p 1) ⊞₂ x) ⊞₂ ((B.F γ' (e p 1) ⊞₂ B.F δ (e p 3)) ⊞₂ z) =
      (B.F γ (e p 0) ⊞₂ y) ⊞₂ ((B.F γ' (e p 1) ⊞₂ B.F δ (e p 3)) ⊞₂ z) := by
  have sub : w736061 p (Finsupp.lapply 1 - Finsupp.lapply 0) :=
    ⟨fun h => by simpa [e] using LinearMap.congr_fun h (e p 1),
      ((w115140.w823771 (p:=p) 1).2.and (w115140.w823771 (p:=p) 0).2).mono fun n hn => by rw [LinearMap.sub_apply, hn.1, hn.2, sub_zero]⟩
  rw [unpack B hγ hγ' hδ sub (d := e p 0 + e p 1)
      (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e]) hx hz,
    unpack B hγ hγ' hδ (w115140.w823771 1) (d := e p 0)
      (by simp [e]) (by simp [e]) (by simp [e]) (by simp [e]) hy hz,
    he, show B.F γ (e p 0 + e p 1) ⊞₂ B.F γ' (e p 1) = B.F γ (e p 0) ⊞₂ B.F γ' (e p 1) from
      B.w231238 hγ hγ' hle]

end

end ErdosWoods.Three.Residue
