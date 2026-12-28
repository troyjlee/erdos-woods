import Three.Residue.Augment
import Three.Residue.Reduction
import P.M34459

/-!
# Interpolation on three rational inputs

The interpolation cost from Project 11, P.M34459, is cubic in
the actual range. The range 4 λ t²³ places it below λ⁴t²³/10.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open w080701.Lift
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem at_least_seven (p : w353565 10 s.J) : 7 ≤ p.1.1 := by
  letI : TowerRow := ⟨2⟩
  exact (h.numeric p).2.1.w868376

theorem cubic_cost : (6 + 6 * 2000) * (4 * shortWidth s) ^ 3 ≤ credit s / 10 := by
  have p := h.pos
  have l := h.positive
  have b : 3841920 * v594492 s ^ 35 ≤ s.lam :=
    h.absorb (le_trans (by norm_num) h.size.huge) (by decide)
  refine le_trans ?_ (div_le_div_of_nonneg_right (show s.lam^4 * (2/v594492 s^2) ≤ credit s by
    unfold credit
    rw [←mul_assoc _ _ (tariff s)]
    exact le_mul_of_one_le_right (by positivity) h.tariff_one) (by norm_num))
  refine le_trans (show _ ≤ (6 + 6 * 2000) * (4 * (s.lam * v594492 s ^ 11)) ^ 3 by
    have wp := h.short_pos
    have a : shortWidth s ≤ s.lam * v594492 s ^ 11 := by
      rw [shortWidth,pow_succ _ 10,←mul_assoc]
      exact mul_le_mul_of_nonneg_left h.spread_small (by positivity)
    gcongr) ?_
  field_simp
  linarith only [b]

variable {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include hA

theorem interpolate (y : Fin 3 → A.M.F) {R D : ℝ}
    (hy : ∀ v, IsRat d (y v) R D) (hR : R ≤ shortWidth s) (hD : D ≤ s.J^2/10) :
    ∃ w, IsRat d w (3 * R + 15) (3 * D + credit s / 10) ∧
      w953472 (s.w109547 4) fun p : w353565 10 s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.w420401 p.1 w) (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (w074350 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.w420401 p.1 (y v)) (yb v) + 13 := by
  have hl : 18 ≤ s.lam := by linarith only [h.tl,h.big]
  have ww := h.short_floor
  have w023496 := h.at_least_seven
  have w513829 : 3 ≤ s.J := by linarith only [hl,h.lJ]
  have w669257 : 0 ≤ R := (w603083 _).trans ((hy 0).range.w847700 A.mass).1
  set ρ := ⌈R⌉₊ + 2 with hρ
  have w964825 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one w669257]
  choose z fin w484530 ht w305471 mean using fun v => (hy v).v189190 hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, w904492.w327685 (z v) ρ := fun v => w438137.1 (w484530 v)
  obtain ⟨range, w263706, w463197⟩ := w978658 int fin
  have w492462 := w724315 int fin
  have w008486 : ((3 * ρ : ℕ) : ℝ) ≤ 4 * shortWidth s := by push_cast; linarith
  have up : 18 * (4 * shortWidth s) ≤ s.lam ^ 3 := by
    have h₁ : 32 * shortWidth s ≤ s.lam ^ 2 := (mul_le_mul_of_nonneg_left h.short_le (by norm_num)).trans h.cover
    have h₂ : 3 * s.lam ^ 2 ≤ s.lam ^ 3 := by
      calc
        _ ≤ s.lam * s.lam ^ 2 := by gcongr; linarith
        _ = s.lam ^ 3 := by ring
    linarith only [h₁,h₂,ww]
  have w830506 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have w021880 := w840692 hA int fin (by linarith only [ww]) w008486
  set E := w524787 z ρ int fin
  have w850081 : |(E.v892529 (v385319 (6, 1))).v463997| ≤ 6 := by
    rw [w263706]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.w219048 hA (v746865.w893040 E.tov999155 fin (v385319 (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (w021880.trans (add_le_add w830506 h.cubic_cost)), ?_⟩
  · have w300822 : 0 ≤ 4 * shortWidth s := by linarith only [ww]
    have log : Real.log (2 * E.H * E.w492462) ≤ s.lam := by
      refine h.log_five (by positivity) ?_
      rw [w492462, show E.H = 3 from rfl]
      push_cast at w008486 ⊢
      linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith only [hl]) (by decide : 3 ≤ 5)]
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 3 := w830506.trans (by
      have a := pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by decide : 2 ≤ 3)
      linarith only [a,hD,sq_nonneg s.J])
    refine (h.reduction hA E (by rw [w492462]; linarith) log htJ).mono le_rfl fun p hp yb => ?_
    obtain ⟨E', red, w566051, e⟩ := w921144 p.1 (w023496 p) int fin
    have h₁ : dist (A.w420401 p.1 (E.v892529 (v385319 (6, 1))).w219048) (A.w420401 p.1 (E.v892529 (v385319 (6, 1)))) ≤ 6 :=
      (w586893 _ _ _).trans ((w979750 (L := A.M.Sub Unit) A.mass _).trans_le w850081)
    have h₂ := (hp E' red (6, 1) w566051).trans (h.tiny_one 3)
    have h₃ := w511303 p.1 (w085346 (w023496 p)) (fun v => A.w420401 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.w420401 p.1 (z v)) (yb v) ≤ 2 + dist (A.w420401 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.w420401 p.1 (y v)) _).trans (by linarith [w586893 p.1 (z v) (y v), w305471 v])
    rw [e] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end Window
end ErdosWoods.Three.Residue
