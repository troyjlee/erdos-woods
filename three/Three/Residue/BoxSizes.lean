import Three.Residue.Augment
import P.M01416

/-!
# The two residue windows for a box

Project 11, P.M01416, specialized to the actual lower bound on the
first modulus. The lifted points are supplied by `on_grid`.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open w080701.w849039 w181844
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem box_sizes (p : w353565 10 s.J) {k k' : ℕ} (hk : 1 ≤ k) (hk' : k < k') :
    w991617 s ((p.1 : ℕ) ^ 2) (s.v115716 2 10 k') (s.v115716 2 10 k) := by
  have base := h.base.2.2
  have w513829 : 18 ≤ s.J := by linarith only [h.big,h.size.tJ]
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.v929462 2 10 :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ 10) ^ (2 + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := 10)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.v929462 2 10 := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have w678616 : ∀ i, 1 ≤ i → s.v929462 2 10 ≤ s.v115716 2 10 i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.w361384 _ _ _, s.w361384 _ _ _, fun X hX => (h.on_grid _ X (w678616 k' (by omega)) hX).2 p,
    fun Y hY => (h.on_grid _ Y (w678616 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.v115716 2 10 k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.v115716, Sc.v115716]
    push_cast
    have pow : (1 : ℝ) ≤ s.v929462 2 10 ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.v929462 2 10 : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.v929462 2 10 : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.v929462 2 10 : ℝ) ^ k * s.v929462 2 10 := by gcongr
      _ ≤ (s.v929462 2 10 : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end Window
end ErdosWoods.Three.Residue
