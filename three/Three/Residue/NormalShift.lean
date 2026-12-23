import P.M80661
import P.M94947

/-!
# A normal segment after an invariant translation

Let p be the metric projection of x to a coordinate cone. Suppose p
is semistable and x depends on finitely many coordinates. Every
positive combination of x and p is orthogonal to every invariant
direction. This follows first at their midpoint by projection and
then on their whole two-generated cone. The flat product formula
and the quadrilateral inequality now show that adding any invariant
vector to x cannot reduce its distance to the coordinate cone.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560
open scoped NNReal

section
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

/-- The projection of the sum of x and its projection is twice that
projection. This avoids referring to an affine ambient space. -/
theorem projectedSum {C : Set X} (hC : w848504 C) (hc : IsClosed C) (x : X) :
    proj C (x ⊞₂ proj C x) = proj C x ⊞₂ proj C x := by
  let p := proj C x
  have h := hC.w014900 hc
  have hp : p ∈ C := w441289 h _
  refine (w024543 h (hC.box _ hp _ hp) ?_).symm
  let q := proj C (x ⊞₂ p)
  have hq : q ∈ C := w441289 h _
  have l : dist (x ⊞₂ x) q ≥ 2 * dist x p := by
    have b : dist x p ≤ dist x ((2:ℝ≥0)⁻¹ • q) :=
      w655158 h x (hC.smul _ _ hq)
    have e := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)
    have a : x ⊞₂ x = (2:ℝ≥0) • x := by
      simpa [one_add_one_eq_two] using w224828 1 1 x
    rw [a]
    exact e.trans_eq (by
      have z := v039638 (2:ℝ≥0) x ((2:ℝ≥0)⁻¹ • q)
      rw [smul_inv_smul₀ (by norm_num : (2:ℝ≥0) ≠ 0)] at z
      simpa using z.symm)
  have t := dist_triangle (x ⊞₂ x) (x ⊞₂ p) q
  have a := w933315 x x x p
  have b := w933315 x p p p
  rw [dist_self] at a b
  change dist (x ⊞₂ p) (p ⊞₂ p) ≤ dist (x ⊞₂ p) q
  linarith only [a,b,t,l]

end

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ : Type}
  {Z : w131897 → Γ} {x : W.M.F}

omit [W.IsDense] in
theorem sum_semistable (h : w521195 (w831599 Z x)) :
    w521195 (x ⊞₂ w831599 Z x) := by
  obtain ⟨C,c⟩ := w140289 (X:=W.M.F) Z
  intro a ha
  have hm : v050344 Z a := fun g _ => ha g
  have e := (w304560 C c (x ⊞₂ w831599 Z x)).2.2.1 _ hm
  unfold w831599 at *
  rw [projectedSum C c] at e
  have u := h a ha
  have scale (v : W.M.F) : w530770 (v ⊞₂ v) a = 2 * w530770 v a := by
    have b : v ⊞₂ v = (2:ℝ≥0) • v := by simpa [one_add_one_eq_two] using w224828 1 1 v
    rw [b,w126598]; norm_num
  rw [scale] at e
  exact e.trans (by linarith only [u])

theorem normal_flat {u : W.M.F} (ha : w748083 x) (hp : w748083 (w831599 Z x))
    (hx : w521195 x) (h : w521195 (w831599 Z x)) (hu : w610132 u) :
    dist (x ⊞₂ u) (w831599 Z x)^2 = dist x (w831599 Z x)^2 + w225675 u ^ 2 := by
  let p := w831599 Z x
  let D : Set W.M.F := {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • p}
  have flat := w717349 x p
  have c : w848504 D := ⟨flat.zero,flat.smul,flat.box⟩
  have orth : ∀ y ∈ D, ∀ v : W.M.F, w610132 v → w530770 y v = 0 := by
    rintro _ ⟨a,b,rfl⟩ v hv
    obtain ⟨I,hI⟩ := id ha
    obtain ⟨J,hJ⟩ := id hp
    obtain ⟨q,_⟩ := w070183 (X:=W.M.F) (I∪J)
    exact (w038301 hx h (sum_semistable h)
      (fun w hw => ⟨hx.w520991 ha hw,h.w520991 hp hw⟩) a b).w520991
      ⟨I∪J,q.box _ (q.smul _ _ (hI.mono Finset.subset_union_left)) _
        (q.smul _ _ (hJ.mono Finset.subset_union_right))⟩ hv
  have xD : x ∈ D := ⟨1,0,by simp⟩
  have pD : p ∈ D := ⟨0,1,by simp⟩
  have a := w243425 c w070370.1 orth xD pD hu w070370.1.zero
  simpa only [w360789,w225675,p] using a.1

theorem normal_shift {u v : W.M.F} (ha : w748083 x) (hp : w748083 (w831599 Z x))
    (hx : w521195 x) (h : w521195 (w831599 Z x)) (hu : w610132 u) (hv : v050344 Z v) :
    dist x (w831599 Z x) ≤ dist (x ⊞₂ u) v := by
  have a := normal_flat ha hp hx h hu
  have b := w282220 x (x ⊞₂ u) v (w831599 Z x)
  have c := (w158376 ((w140289 Z).1.w014900 (w140289 Z).2) x).2 _ hv
  have d := congrArg (fun z:ℝ => z^2) (w809199 x u)
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_comm v,dist_comm (w831599 Z x) x] at b
  change dist x (w831599 Z x)^2 + dist (w831599 Z x) v^2 ≤ dist x v^2 at c
  linarith only [a,b,c,d]

end ErdosWoods.Three.Residue
