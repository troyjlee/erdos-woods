import Three.Residue.Projection

/-!
# Good reduction on the restricted interval

This version of Project 11's M90324 counts only λ^15 for the
local polynomial term and J^5 for the full logarithmic weight.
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
include h hA

theorem reduction {k : ℕ} (E : v746865.w494126 A k) (hR : (E.w492462 : ℝ) ≤ s.lam ^ 5)
    (hlog : Real.log (2 * E.H * E.w492462) ≤ s.lam ^ 5) (hD : ∑ v, d.D (E.z v) ≤ s.J ^ 4) :
    w953472 (s.w109547 5) fun p : w353565 10 s.J =>
      ∀ E' : w904492.v999155 (A.res p.1).M k, E.w540751 p.1 E' →
      ∀ x : ℤ × ℤ, E'.w932892 (x.1, x.2) →
        dist (A.w420401 p.1 (E.v892529 (v385319 x))) (E'.v892529 (x.1, x.2)) ≤
          s.w109547 5 := by
  obtain ⟨f, h0, sum, loc⟩ := hA.goodReduction E
  have l2 : 2000 ≤ s.lam := by linarith only [h.tl,h.big]
  have lp := h.positive
  have extra : 2000 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ s.J ^ 4 := by
    calc
      _ ≤ 2000 * E.w492462 ^ 2 * s.lam ^ 5 := by gcongr
      _ ≤ s.lam * (s.lam ^ 5) ^ 2 * s.lam ^ 5 := by gcongr
      _ = s.lam ^ 16 := by ring
      _ ≤ s.lam ^ (6 * 4) := pow_le_pow_right₀ (by linarith only [l2]) (by decide)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h.six _
  refine (h.signed (a := 5) (b := 6) (c := 10) (k := 5) (by decide) f h0
    (fun T => (sum T).trans ?_)).mono le_rfl fun p hp E' red x off => ?_
  · calc
      _ ≤ 2 * E.w492462 * (2 * s.J ^ 4) := by gcongr; linarith only [extra,hD]
      _ = 4 * E.w492462 * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith only [hR,h.gap (show 4 ≤ s.lam by linarith only [l2]) (show 5 < 6 by decide)]
      _ = s.J ^ 5 := by ring
  · refine (pow_le_pow_iff_left₀ dist_nonneg (h.tiny 5).le two_ne_zero).1
      (((loc p.1 E' red).2 x off).trans ?_)
    rw [Sc.w109547, ←pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h0 _)) hp
    rw [pow_succ']
    gcongr
    all_goals linarith only [l2]

end Window
end ErdosWoods.Three.Residue
