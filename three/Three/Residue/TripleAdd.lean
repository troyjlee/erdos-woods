import Three.Residue.Triplet
import P.M40593

/-!
# Adding the negative term to the three-point interpolation

As in Project 11 (P.M40593), use the one-parameter interpolation
before adding the term supported on the coordinate set I.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w080701.Lift

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem rat_loss : 100 * loss s.lam = s.w109547 1 := by
  rw [loss,Sc.w109547,pow_one]
  have p := h.positive
  field_simp

theorem first_loss : 100 * s.w109547 2 ≤ s.w109547 1 :=
  h.step (by linarith only [h.big,h.tl]) _

theorem product_floor : 10^6 ≤ s.lam * v594492 s ^ 2 :=
  (h.big.trans h.tl).trans (le_mul_of_one_le_right h.positive.le (one_le_pow₀ h.one))

theorem four_to_five : 10 * s.lam^4 ≤ s.lam^5 := by
  rw [pow_succ' _ 4]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.big,h.tl]) (pow_nonneg h.positive.le _)

theorem sum_budget {D : ℝ} (hD : D ≤ s.J) : 3 * D + 3 * s.lam ^ 5 ≤ 2 * s.J ^ 2 := by
  have hi : 3 ≤ s.J := by linarith only [h.big,h.size.tJ]
  nlinarith only [hD,hi,h.power (show 5 ≤ 6 by decide)]

variable {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include hA

theorem triple_add (y : Fin 3 → A.M.F) {R D : ℝ} (I : Finset v642603) (θ : ℝ≥0)
    (hy : ∀ v, IsRat d (y v) R D) (hR : 4 * R ≤ width s) (hD : D ≤ s.J)
    (hI : H (w886509 I) ≤ v594492 s ^ 2) (hθ : θ ≤ 2 * s.lam) :
    ∃ w, IsRat d w (3 * R + 2 * s.lam * v594492 s ^ 2 + 16) (3 * D + s.lam ^ 5) ∧
      w953472 (s.w109547 4) fun p : w353565 10 s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6 ⊞₂
          θ • w457746 (A.res p.1) I) ≤ ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 15 := by
  have wm := h.width_floor
  have hi := h.scale
  have cp : s.lam ^ 2 ≤ s.lam ^ 4 := pow_le_pow_right₀ (by linarith only [hi]) (by decide)
  obtain ⟨u, rat, tag⟩ := h.interpolate hA y hy (by linarith only [wm,hR]) hD
  obtain ⟨n₀, hn, nr⟩ := h.negative hA I hI
  have ha : IsRat d (θ • n₀) (2 * s.lam * v594492 s ^ 2) (2 * s.lam ^ 2) := by
    refine (hn.smul hA θ).mono (by gcongr) ?_
    rw [sq, ← mul_assoc]
    gcongr
  have ne : dist (θ • n₀) (θ • w457746 A.tow058570 I) ≤ 1 := by
    rw [w903466.v039638]
    calc
      _ ≤ 2 * s.lam * s.w109547 2 := mul_le_mul hθ nr dist_nonneg (by linarith only [hi])
      _ = 2 * s.w109547 1 := by
        rw [Sc.w109547,Sc.w109547]
        have := h.positive
        field_simp
      _ ≤ 1 := by
        rw [Sc.w109547,pow_one,←div_eq_mul_inv,div_le_one h.positive]
        exact hi
  have budget := h.sum_budget hD
  have room := h.four_to_five
  obtain ⟨w, hw, -, red⟩ := h.rounded hA rat ha (by linarith only [wm,hR])
    (by linarith only [wm,h.width_room]) (by linarith only [budget,room,sq_nonneg s.J,sq_nonneg s.lam,cp])
    (by linarith only [h.power (show 2 ≤ 6 by decide),h.height_bound,sq_nonneg s.J])
  refine ⟨w, hw.mono (by linarith only [h.close_radius])
    (by linarith only [room,h.cost_small,cp,sq_nonneg s.lam]), (tag.v873474 red).mono ?_ ?_⟩
  · linarith only [h.shrink (show 5 ≤ 20 by decide), h.step hi 4]
  · intro p hp yb
    have h₃ := (w586893 p.1 _ _).trans ne
    rw [v746865.w817772 p.1 θ (w457746 _ I), w292716] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add hp.2 ((w933315 _ _ _ _).trans
      (add_le_add (hp.1 yb) h₃))).trans ?_)
    linarith only [h.close_radius]

end Window
end ErdosWoods.Three.Residue
