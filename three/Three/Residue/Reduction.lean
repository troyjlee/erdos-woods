import Three.Residue.Projection

/-!
# Good reduction on the restricted interval

This version of Project 11's M90324 counts only λ⁹ for the
local polynomial term. We charge the rank directly to λ instead
of bounding it by J to improve the rare-event threshold.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

namespace Window
variable [v080436] {s : Sc} (h : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include h
theorem log_five {x : ℝ} (e : 0 ≤ x) (u : x ≤ s.lam ^ 5) : Real.log x ≤ s.lam ^ 2 := by
  rcases e.eq_or_lt with e | e
  · rw [← e,Real.log_zero]
    exact sq_nonneg _
  have hl := h.positive
  refine (Real.log_le_log e u).trans ?_
  rw [Real.log_pow, sq]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_self hl.le) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by push_cast; linarith only [h.tl,h.big]) hl.le)

include hA

theorem reduction {k : ℕ} (E : v746865.w494126 A k) (hR : (E.w492462 : ℝ) ≤ s.lam ^ 3)
    (hlog : Real.log (2 * E.H * E.w492462) ≤ s.lam ^ 2) (hD : ∑ v, d.D (E.z v) ≤ s.J ^ 3) :
    w953472 (s.w109547 5) fun p : w353565 10 s.J =>
      ∀ E' : w904492.v999155 (A.res p.1).M k, E.w540751 p.1 E' →
      ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
        dist (A.w420401 p.1 (E.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤
          s.w109547 3 := by
  obtain ⟨f, h0, sum, loc⟩ := hA.goodReduction E
  have l2 : 2000 ≤ s.lam := by linarith only [h.tl,h.big]
  have jp := h.size.Jpos
  have lp := h.positive
  have extra : 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ s.J ^ 3 := by
    calc
      _ ≤ 2000 * E.w492462 ^ 2 * s.lam ^ 2 := by gcongr
      _ ≤ s.lam * (s.lam ^ 3) ^ 2 * s.lam ^ 2 := by gcongr
      _ = s.lam ^ 9 := by ring
      _ ≤ s.lam ^ (3 * 3) := pow_le_pow_right₀ (by linarith only [l2]) (by decide)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h.cube _
  refine (h.signed (a := 5) (b := 7) (c := 6) (k := 3) (by intro n hn; omega) (by decide)
    (fun p => 4 * f p / s.lam^4) (fun p => div_nonneg (mul_nonneg (by norm_num) (h0 _)) (pow_nonneg lp.le _))
    (fun T => ?_)).mono le_rfl fun p hp E' red x off => ?_
  · have cr : 16 * (E.w492462 : ℝ) ≤ s.lam ^ 4 := by
      apply le_trans (mul_le_mul_of_nonneg_left hR (by norm_num))
      rw [show s.lam ^ 4 = s.lam * s.lam ^ 3 by ring]
      gcongr; linarith
    simp only [div_mul_eq_mul_div, ←Finset.sum_div, mul_assoc, ←Finset.mul_sum]
    rw [div_le_iff₀ (pow_pos lp _), mul_comm (s.J^3)]
    calc
      _ ≤ 4 * (2 * E.w492462 * (2 * s.J ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (sum T).trans (by gcongr; linarith only [extra,hD])
      _ = (16 * E.w492462) * s.J ^ 3 := by ring
      _ ≤ s.lam ^ 4 * s.J ^ 3 := by gcongr
  · refine (pow_le_pow_iff_left₀ dist_nonneg (h.tiny 3).le two_ne_zero).1
      (((loc p.1 E' red).2 x off).trans ?_)
    rw [Sc.w109547, ←pow_mul]
    rw [show s.lam ^ 7 * (4 * f p.1 / s.lam^4) = s.lam ^ 3 * (4 * f p.1) by field_simp] at hp
    apply le_trans _ hp
    rw [←mul_assoc, mul_comm _ (4 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (h0 _)

end Window
end ErdosWoods.Three.Residue
