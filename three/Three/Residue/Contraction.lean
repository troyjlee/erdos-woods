import P.M80661

/-!
# Contractive descent for translation errors

The exact order on equivariant flags was transitive in Project 11, P.M80661.
We need a quantitative version without a factor of two. Insert a fresh
coordinate D and subtract it from the test coordinate before transporting.
The change of variables E = (E − D) + D recovers the test after projecting
away D. This costs no error because the projection is nonexpansive.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829

open private w357961.w080701.w007543 from P.M80661

section
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type}
  [Fintype Γ] [AddCommGroup Γ] {x y : (w131897 → Γ) → W.M.F}

theorem descent {δ : ℝ} (hx : Eqv x) (hy : w762319 y) (h : Le x y)
    {Z : w131897 → Δ} {f : Δ → Γ} {z : W.M.F} (hz : v050344 Z z)
    (h' : w074979 δ y Z f z) : w074979 δ x Z f z := by
  intro E hE hi
  obtain ⟨D, t⟩ := w445927 hE hi
  let A := fun ω => E ω + -D ω
  have left : v810589 A D Z := t.left fun p => -p.1
  have exact_proj : ∀ {B : w131897 → Γ}, v810589 A B Z → v810589 E B Z →
      w704569 (fun ω => A ω + B ω) (v908891 E Z) →
      w831599 (v908891 E Z) ((y B ⊞₂ z) ⊞₂ x A) =
        x (fun ω => A ω + B ω) ⊞₂ z := by
    intro B u v sub
    have u' := u.left Prod.fst
    have fix := ((w140289 (X := W.M.F) (v908891 E Z)).1.box _
      ((hx.v062926 u'.w368121).mono sub) _ (hz.mono (w240671 E Z)))
    rw [← (w357961.w080701.w007543 hx hy hz u).2, (w357961.w080701.w007543 hx hy hz u).1,
      ← h _ _ u.w405995, ← (w357961.w080701.w007543 hx hy hz u').1,
      w106827 v.w638548 (w656511 _) (hy.w252960 B u.w947007)
        (hy.eqv.v062926 u.w947007) fix]
    exact w999090 ((w140289 _).1.w014900 (w140289 _).2) fix
  have raw := (w933315 _ (x A) _ (x A)).trans
    (show dist (y (fun ω => D ω + f (Z ω)) ⊞₂ z) (y D ⊞₂ z) + dist (x A) (x A) ≤ δ by
      rw [dist_self, add_zero]
      exact h' D t.w947007 t.w160686)
  have small := ((w576907 ((w140289 (X := W.M.F) (v908891 E Z)).1.w014900 (w140289 _).2)).dist_le_mul _ _).trans
    ((one_mul _).trans_le raw)
  have eq₁ : (fun ω => A ω + (D ω + f (Z ω))) = fun ω => E ω + f (Z ω) := by
    funext ω
    dsimp only [A]
    abel
  have eq₂ : (fun ω => A ω + D ω) = E := by funext ω; simp [A]
  change dist (w831599 (v908891 E Z) ((y (fun ω => D ω + f (Z ω)) ⊞₂ z) ⊞₂ x A))
    (w831599 (v908891 E Z) ((y D ⊞₂ z) ⊞₂ x A)) ≤ δ at small
  rw [exact_proj (left.right f) (t.right f) (by
      rw [eq₁]; exact w733382 (fun p : Γ × Δ => p.1 + f p.2) (v908891 E Z)),
    exact_proj left t (by rw [eq₂]; exact w918754 E Z), eq₁, eq₂] at small
  exact small

end

end ErdosWoods.Three.Residue
