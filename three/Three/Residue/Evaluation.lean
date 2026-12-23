import Three.Residue.Recover
import P.M52037

/-!
# Evaluating the sheared grid

Apply the pointwise comparison of M52037 with the revised
reduction bound. Each prime avoiding the finitely many forbidden
values yields the same norm estimate for the full grid.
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

theorem valid (p : w353565 10 s.J) :
    w111917 p.1 2 (v594492 s) (v066965 s) s.lam := by
  have ht := win.big
  have w326185 := win.tl
  have w308795 := win.lJ
  have w513829 : 2 ≤ s.J := by linarith
  have w798810 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < v594492 s := by linarith
  refine ⟨⟨?_, win.eta.1, win.eta.2, by linarith, by linarith⟩, rfl, ht,
    by norm_num; linarith, win.room (by decide)⟩
  exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)

theorem avoiding (k Q : ℕ) (hQ : 1 ≤ Q) (hk : (k : ℝ) ≤ s.lam) (w463900 : Real.log Q ≤ 2 * s.J) :
    w953472 (s.w109547 1) fun p : w353565 10 s.J =>
      ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  have hn := win.primes (show 10 ≤ 10 by decide)
  have hC : 2 * 2 + 2 ≤ s.J := by linarith only [win.big,win.size.tJ]
  have h2 := win.power (show 2 ≤ 2 by decide)
  have w308795 := win.lJ
  have hl := win.positive
  have w513829 : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, w953472 (s.w109547 2) fun p : w353565 10 s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine w953472.w162647 (by omega) ?_
    have w573381 : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans w308795)
    have w961853 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.w109547 2 * s.J ^ 9 := by
      rw [Sc.w109547, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ w513829 (by norm_num)
    have h₃ : 0 ≤ s.w109547 2 := by unfold Sc.w109547; positivity
    calc _ ≤ (2 * 2 + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.w109547 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (w953472.w104199 one).mono ?_ fun _ h => h
  calc k * s.w109547 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.w109547; gcongr
    _ = s.w109547 1 := by unfold Sc.w109547; field_simp

include hA

theorem evaluate {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.w152852 (z v))
    (hz : ∀ v, w904492.w327685 (z v) R) (hQ : 1 ≤ Q) (hk : (k:ℝ) ≤ s.lam) (hR' : 16 * (R:ℝ) ≤ s.lam ^ 2)
    (w463900 : Real.log Q ≤ 2 * s.J) (hD : ∑ v, d.D (z v) ≤ s.J ^ 3) :
    w953472 (2 * s.w109547 1) fun p : w353565 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
      dist (A.w420401 p.1 ((w220366 z R hf hz).v892529 (v385319 (Q, 1))))
        (w512847 (K := AlgebraicClosure (ZMod p.1)) p.1 (v272779 k) x Q) ≤
          ∑ v, dist (A.w420401 p.1 (z v)) (x v) + 1 := by
  have hdvd := win.avoiding
  have anti := @Window.shrink _ s win
  have hl := win.scale
  have w308795 := win.lJ
  have hR : (R:ℝ) ≤ s.lam^2 := by linarith only [hR',Nat.cast_nonneg (α := ℝ) R]
  have w492462 : ((w220366 z R hf hz).w492462 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (w220366 z R hf hz).w492462 = k * R := by simp [w904492.v999155.w492462, w220366, w480057]
    rw [this, Nat.cast_mul]
    gcongr
  have w423081 := win.reduction hA
    (w220366 z R hf hz) (by
      have : (w220366 z R hf hz).w492462 = k * R := by simp [w904492.v999155.w492462, w220366, w480057]
      rw [this, Nat.cast_mul]
      linarith only [mul_le_mul hk hR' (by positivity) win.positive.le])
    (win.log_five (by positivity) ?_) hD
  · refine (w423081.v873474 (hdvd k Q hQ hk w463900)).mono (by linarith [anti (show 1 ≤ 4 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (w308795.trans (this.trans p.2.1))
    have hc := v645675.w224038 (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := w480057 (M := (A.res p.1).M) hc (fun v => A.w420401 p.1 (z v)) R
      fun v => v746865.w267651 _ (hz v)
    have off : D.w932892 ((Q : ℤ), (1 : ℤ)) := w114461 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.v892529 ((Q : ℤ), (1 : ℤ)) = w512847 p.1 (v272779 k) D.z Q := by
      rw [w994040 p.1 hc (A.res p.1).mass D (fun v => v645675.w248672 _ v), ← D.w775319 off, Int.cast_one]
    have h₂ := w511303 p.1 hc D.z x Q
    have h₃ : s.w109547 3 ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le 3)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((w220366 z R hf hz).H : ℝ) * (w220366 z R hf hz).w492462 ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end Window
end ErdosWoods.Three.Residue
