import Three.Residue.PairMinor
import P.M71466
import P.M14974
import P.M04225

/-!
# Interpolants with exact minors

Retain the order and the product identity with an independent input,
so that untouched coordinates can be added to either side of a move.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w357961.w560388.v362312
open w439130.E.w999802
open w357961.w080701.w849039 w357961.w080701.w502244 w357961.w080701.w551233
namespace Table
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {k : ℕ}
  {c : Fin k → ℤ} {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ]

def Major (c : Fin k → ℤ) (X : (w131897 → Γ) → ℤ → W.M.F) :=
  (∀ v, w762319 (fun E => X E v)) ∧
  ∃ Y : (w131897 → Γ) → W.M.F, w762319 Y ∧
    Le (fun E => ((k:ℝ≥0) - 4) • X E 0) Y ∧
    ∀ {Θ : Type} {E : w131897 → Γ} {Z : w131897 → Θ} {y : Fin k → W.M.F},
      w369767 E → Indep E Z → (∀ a, v050344 Z (y a)) →
        w512847 p c (fun a => X E (c a) ⊞₂ y a) 0 = Y E ⊞₂ w512847 p c y 0

variable {D : v873289 W} {η : ℝ} {l : ℝ≥0} (L : w057328 D η l)
  (h : w080701.w478944 p η l) (hk : 3 ≤ k)
  (hc : Function.Injective fun a => (c a : ZMod p))

include h hc in
theorem stationary {j n : ℕ} (hj : j ≤ n) (r : ℝ≥0) :
    Major c (fun (E : w131897 → ZMod (p^n)) (_ : ℤ) => r • (L.G j).up n E) := by
  have good := w990687 hj (L.good j).w228972
  have smaller : Le ((L.G j).up n) ((L.G j).up n) :=
    w968797 hj (L.good j).flat
  refine ⟨fun _ => w352282.w238697 good r, fun E => (k:ℝ≥0) • r • (L.G j).up n E,
    w352282.w238697 (w352282.w238697 good r) k, (smaller.smul r).v113715 tsub_le_self, ?_⟩
  intro Θ E Z y hE hind hy
  dsimp only
  rw [smul_smul]
  exact w856468 L h hj hc hE hind hy _ _

section
variable [Fintype Δ] [AddCommGroup Δ]
variable {X : (w131897 → Γ) → ℤ → W.M.F} {X' : (w131897 → Δ) → ℤ → W.M.F}

include hc in
theorem Major.product (a : Major c X) (b : Major c X') :
    Major c fun E v => v224196 (fun A => X A v) (fun B => X' B v) E := by
  obtain ⟨hx,Y,hy,le,comp⟩ := a
  obtain ⟨hx',Y',hy',le',comp'⟩ := b
  refine ⟨fun v => w285264 (hx v) (hx' v), v224196 Y Y', w285264 hy hy', ?_, ?_⟩
  · have joint := w117118 (w352282.w238697 (hx 0) _) (w352282.w238697 (hx' 0) _)
      hy.eqv hy'.eqv le le'
    unfold w357961.w560388.v362312.v224196 at joint ⊢
    simp only [w658576]
    exact joint
  intro Θ E Z y hE hi hz
  let A := fun ω => (E ω).1
  let B := fun ω => (E ω).2
  have hu : w369767 (v908891 A B) := hE
  have hi₂ : Indep B Z := hi.mono (fun _ _ e => (Prod.ext_iff.1 e).2) (fun _ _ e => e)
  have hi₁ : Indep A (v908891 B Z) := by
    exact w426155 hu.v255836 hi
  have assoc : ∀ (x : W.M.F) (x' : W.M.F) (w : W.M.F), w521195 x → v050344 A x →
      v050344 B x' → v050344 Z w → (x ⊞₂ x') ⊞₂ w = x ⊞₂ (x' ⊞₂ w) :=
    fun x x' w n e f g => (w408906 hi₁ n e
      (f.mono fun _ _ he => (Prod.ext_iff.1 he).1)
      (g.mono fun _ _ he => (Prod.ext_iff.1 he).2)).2.symm
  have hK := fun v => (hx' v).eqv.v062926 hu.snd
  have hyb : ∀ v, v050344 (v908891 B Z) (X' B (c v) ⊞₂ y v) := fun v =>
    w005887 ((hK (c v)).mono fun _ _ e => (Prod.ext_iff.1 e).1)
      ((hz v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have hA : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hY : v050344 Z (w512847 p c y 0) := w118409 hA hz 0
  change w512847 p c (fun v => (X A (c v) ⊞₂ X' B (c v)) ⊞₂ y v) 0 =
    (Y A ⊞₂ Y' B) ⊞₂ w512847 p c y 0
  rw [show (fun v => (X A (c v) ⊞₂ X' B (c v)) ⊞₂ y v) =
      fun v => X A (c v) ⊞₂ (X' B (c v) ⊞₂ y v) from funext fun v =>
        assoc _ _ _ ((hx (c v)).w252960 _ hu.v206528) ((hx (c v)).eqv.v062926 hu.v206528)
          (hK _) (hz v),
    comp hu.v206528 hi₁ hyb, comp' hu.snd hi₂ hz]
  exact (assoc _ _ _ (hy.w252960 _ hu.v206528) (hy.eqv.v062926 hu.v206528)
    (hy'.eqv.v062926 hu.snd) hY).symm

end
end Table
end ErdosWoods.Three.Residue
