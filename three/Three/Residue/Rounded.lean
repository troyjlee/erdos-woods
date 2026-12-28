import Three.Residue.ShortGrid
import Three.Residue.Evaluation
import P.M55760

/-!
# Rounding the extension grid

The rounded pair is scaled by the lower window size. We track the
actual integer range instead of charging λ² throughout Project 11's
M55760 argument. The extra two units cover subsequent centering.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open v645675 w439130.E.w969710
open w439130.E.w999802 (w875686)
namespace Window
variable [v080436] {s : Sc} (win : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include win

include hA

theorem combine {y z : A.M.F} {B B' : ℝ}
    (hy : IsRat d y (v594492 s + 1) B) (hz : IsRat d z (v594492 s + 1) B')
    (hb : B ≤ s.J ^ 2 / 2) (hb' : B' ≤ s.J ^ 2 / 2) :
    ∃ w, IsRat d w (v594492 s + 1 + (v594492 s + 1) + 1) (B + B' + narrow s) ∧
      w953472 (s.w109547 1) fun p : w353565 10 s.J =>
        dist (A.w420401 p.1 w) (A.w420401 p.1 y ⊞₂ A.w420401 p.1 z) ≤ s.w109547 1 := by
  have e : v594492 s + 1 ≤ 2 * width s := by linarith only [win.tl,win.wide,win.one]
  obtain ⟨w,r,_,g⟩ := win.rounded hA hy hz e e
    (by linarith [sq_nonneg s.J]) (by linarith [sq_nonneg s.J])
  have b : charge s ≤ narrow s := by
    refine win.charge_height.trans (le_trans ?_ win.narrow_floor)
    rw [show (19:ℕ) = 5 + 14 by decide, pow_add, ←mul_assoc, pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((win.room (show 5 ≤ 40 by decide)).trans (le_self_pow₀ (by linarith only [win.scale])
        (by decide : 2 ≠ 0))) win.positive.le) (pow_nonneg win.pos.le 14)
  refine ⟨w, r.mono (by linarith only [win.radius_bound,win.tiny_one 5]) (by linarith only [b]),
    g.mono (win.shrink (by decide)) fun p hp => hp.trans
      (win.radius_bound.trans (win.shrink (by decide)))⟩

theorem expand {j : ℕ} {𝒮 : w181769.w889322 A 2 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
    (U : w181769.v232698 d 𝒮 j (shortCount (v594492 s) + 2) 1 ε₁ ε₂ D₁ D₂)
    (hj : j < 2) (w731726 : D₁ ≤ s.J ^ 2 / 2) (w027689 : D₂ ≤ s.J ^ 2 / 2) :
    ∃ (y z : Fin (shortCount (v594492 s) + 2) → A.M.F) (R : ℕ) (r : ℝ), (R : ℝ) + 2 ≤ 4 * s.lam * v594492 s ∧
    (∀ v, A.w152852 (z v) ∧ w904492.w327685 (z v) R ∧ |(z v).v463997| ≤ 2 ∧ w225675 (y v) = r ∧ dist (z v) (v467792 v • y v) ≤ 2 ∧
      dist (z v).w219048 (v467792 v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ shortSum (v594492 s) * (lo (v066965 s) s.lam * (D₁ + D₂ + narrow s)) ∧
    w953472 (ε₁ + ε₂ + s.w109547 1) fun p => ∀ v,
      dist (A.w420401 p.1 (y v)) ((𝒮 p).v133105 (U.x p v)) ≤ lo (v066965 s) s.lam * (ε₁ + ε₂) + 5 := by
  have hw := win.window
  have ht := win.ord
  have w326185 := win.tl
  have w308795 := win.lJ
  have w376869 : 8 * v594492 s ≤ s.lam := by
    simpa only [pow_one] using win.absorb (show 8 ≤ v594492 s by linarith only [win.big])
      (show 1 < 40 by decide)
  have hlo : 0 ≤ lo (w439130.w181769.v066965 s) s.lam := by linarith [hw.w406919]
  have e : (w170394 (w439130.w181769.v066965 s) s.lam : ℝ) = lo (w439130.w181769.v066965 s) s.lam := Real.coe_toNNReal _ hlo
  have w513829 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, w418967⟩ := win.combine hA U.w211068 U.w402857 w731726 w027689
  set c := w170394 (w439130.w181769.v066965 s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (v594492 s + 1 + (v594492 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (shortCount (v594492 s) + 2), ∃ u, A.w152852 u ∧ w322661 u 1 R ∧
      d.D u ≤ v467792 v * (c * (D₁ + D₂ + narrow s)) ∧ dist u (v467792 v • c • w) ≤ 2 ∧ |u.v463997| ≤ 2 := by
    intro v
    have w573381 : (v467792 v : ℝ) ≤ 1 := by unfold v467792; split_ifs <;> norm_num
    obtain ⟨u, fin, w484530, hD, w305471, mean⟩ := (hz.smul hA (v467792 v)).v189190 hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (v594492 s + 1 + (v594492 s + 1) + 1) := by positivity
        nlinarith [(v467792 v).2])
    exact ⟨u, fin, w484530, hD, by simpa using w305471, by simpa using mean⟩
  choose u fin w484530 hD w305471 mean using round
  have w850081 : ∀ v, (v467792 v • U.g v • c • w).v463997 = 0 := fun v => by
    rw [w560912.w064075, (w099116 _ _).2, hz.mean, mul_zero]
  have w752278 : ∀ v, dist (U.g v • u v) (v467792 v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (v467792 v), _root_.dist_smul]
    exact w305471 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, w225675 (c • w), ?_, fun v => ⟨(fin v).v481252 _,
    w438137.1 ((w840213 (U.g v)).2 (w484530 v)), by rw [(w099116 _ _).2]; exact mean v, by rw [w225675, w225675, ← _root_.dist_smul (U.g v) (c • w) 0, w834850], w752278 v,
    (w473092 (w280452 A) _ (w850081 v)).1.trans (w752278 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    have bound := Nat.ceil_lt_add_one (show 0 ≤
      (c:ℝ) * (v594492 s + 1 + (v594492 s + 1) + 1) + 2 by positivity)
    unfold R
    nlinarith only [bound, hc, mul_le_mul_of_nonneg_right hc win.pos.le,
      mul_le_mul_of_nonneg_left (show (10:ℝ) ≤ v594492 s by linarith only [win.big])
        win.positive.le,win.scale]
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.w316874 _ (fin v)
      _ ≤ ∑ v, (v467792 v : ℝ) * (c * (D₁ + D₂ + narrow s)) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, w809233.w887932, e, shortSum]
        push_cast
        ring
  · have hti : lo (w439130.w181769.v066965 s) s.lam * s.w109547 1 ≤ 1 := by
      rw [Sc.w109547, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.w135209.v873474 U.lift₂).v873474 w418967).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [w484024]
    refine v645675.w012465 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.w015129 U.w442218 (fun E E' hE w745764 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [v645675.w501155, w379801.w460046, w379801.w046540, v746865.w817772, w903466.v039638, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (w933315 _ _ ((𝒮 p).v133105 ((𝒮 p).T.w950745 j 1 E))
      ((𝒮 p).v133105 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' w745764]

end Window
end ErdosWoods.Three.Residue
