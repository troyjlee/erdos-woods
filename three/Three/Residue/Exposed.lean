import P.M11504
import P.M91256
import P.M07851

/-!
# Gaussian extrapolation on a common arithmetic residue space

The mesh lies below the linear profile. Consequently twice the latter
minus the former is an admissible nonnegative profile. It gives a second
Gaussian endpoint whose midpoint with the mesh is the linear profile.
-/

set_option autoImplicit false
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w560388
open w903466 w080701

def GaussianMid {L : Type} [w694147 L] (w x : w560912 L) : Prop :=
  v645707 x ∧ ∃ y, v645707 y ∧ x ⊞₂ y = (2 : ℝ≥0) • w

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}
variable {D : v873289 W} (S : w911996 D) [W.IsDense] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod (p ^ n)}

open private w911996.splitGram from P.M11504

private theorem profile_sum {f g k : ℝ → ℝ≥0} (hf : w727035 p f) (hg : w727035 p g)
    (hk : w727035 p k) (eq : f = g+k) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    S.v248192 f n E a = S.v248192 g n E a ⊞₂ S.v248192 k n E a := by
  have A := w911996.splitGram S hf hg hk hf eq hE a
  have B := w911996.splitGram S hf hg hk hg eq hE a
  have C := w911996.splitGram S hf hg hk hk eq hE a
  rw [w206583] at A
  rw [w044525, w206583] at B
  rw [w044525, w044525 (S.v248192 k n E a) (S.v248192 g n E a), w206583] at C
  apply eq_of_dist_eq_zero
  have key := w828581 (S.v248192 f n E a) (S.v248192 g n E a) (S.v248192 k n E a)
  apply sq_eq_zero_iff.mp
  rw [v758105,w909958]
  have nonneg := sq_nonneg (dist (S.v248192 f n E a) (S.v248192 g n E a ⊞₂ S.v248192 k n E a))
  rw [v758105,w909958] at nonneg
  linarith only [key, A, B, C, nonneg]

theorem w911996.extrapolate {f g : ℝ → ℝ≥0} (hf : w727035 p f) (hg : w727035 p g)
    (hle : g ≤ f) (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    GaussianMid (S.v248192 f n E a) (S.v248192 g n E a) := by
  have hk := (hf.add hf).v121055 hg.1.1
  have e : f + f = g + (f + f - g) :=
    (add_tsub_cancel_of_le (hle.trans (le_add_self))).symm
  refine ⟨S.w826521 hg hE a, _, S.w826521 hk hE a, ?_⟩
  rw [← profile_sum S (hf.add hf) hg hk e hE a, profile_sum S (hf.add hf) hf hf rfl hE a]
  simpa [one_add_one_eq_two] using w224828 1 1 (S.v248192 f n E a)

omit [W.IsDense] [NeZero p] in
theorem GaussianMid.image (c : Core W) (w x : c.W'.M.F) (h : GaussianMid w x) :
    GaussianMid (c.v133105 w) (c.v133105 x) := by
  obtain ⟨hx, y, hy, hm⟩ := h
  refine ⟨?_, c.v133105 y, ?_, ?_⟩
  · unfold v645707; rwa [(c.w823708 x).1, (c.w870966 x x).2]
  · unfold v645707; rwa [(c.w823708 y).1, (c.w870966 y y).2]
  · rw [←c.w046540, hm, c.w460046]

end w357961.w560388
