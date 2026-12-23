import Three.Residue.Rounded
import P.M27142

/-!
# The cost of evaluating an extension grid

Let T be the sum of the scalar weights and ℓ the lower window
parameter. Charge the height loss in units of Tℓ instead of λ.
Both the number of points and the rounded radius are at most λt².
In particular one may apply M74735, avoiding the later λ^15 bound.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

open v645675 w439130.E.w969710

def stages [v080436] (s : Sc) : ℕ := w124642 (v594492 s) + 2
def factor [v080436] (s : Sc) : ℝ :=
  (v333875 (v594492 s) : ℝ) * lo (v066965 s) s.lam
def overhead [v080436] (s : Sc) : ℝ := credit s * v594492 s ^ 14

namespace Window
variable [v080436] {s : Sc} (win : Window s)
include win

theorem steps : (stages s : ℝ) ≤ s.lam :=
  w601711.v728609 win.big (win.room (by decide))

theorem range (R : ℕ) (h : (R:ℝ) + 2 ≤ 4 * s.lam * v594492 s) :
    (R:ℝ) ≤ s.lam * v594492 s ^ 2 := by
  calc
    _ ≤ 4 * s.lam * v594492 s := by linarith only [h]
    _ ≤ v594492 s * s.lam * v594492 s := by
      have lp := win.positive
      have ht := win.pos
      gcongr
      linarith only [win.big]
    _ = _ := by ring

theorem stages_ratio : ((stages s : ℝ) + 1) * s.lam ≤ 4 * factor s := by
  have u := win.window.w406919
  have p := win.positive
  unfold factor stages
  rw [w601711.w941356]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (w124642 (v594492 s))]

theorem factor_pos : 0 < factor s := by
  have hp := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) (stages s))
    zero_lt_one) win.positive
  linarith only [hp,win.stages_ratio]

theorem factor_sq : factor s ≤ s.lam ^ 2 := by
  unfold factor
  rw [w601711.w941356, sq]
  have q := win.steps
  unfold stages at q
  push_cast at q
  have p := win.positive
  exact mul_le_mul (by linarith only [q,Nat.cast_nonneg (α:=ℝ) (w124642 (v594492 s))])
    win.window.lo_le (by linarith only [p,win.window.w406919]) p.le

theorem normalized_range (R : ℕ) (h : (R:ℝ) + 2 ≤ 4 * s.lam * v594492 s) :
    (stages s:ℝ) * R + 2 * stages s ≤ factor s * (32 * v594492 s) := by
  have lp := win.positive
  have ht := win.pos
  have fp := win.factor_pos
  calc
    _ = (stages s:ℝ) * ((R:ℝ) + 2) := by ring
    _ ≤ stages s * (4 * s.lam * v594492 s) := by gcongr
    _ = (stages s * s.lam) * (4 * v594492 s) := by ring
    _ ≤ (4 * factor s) * (4 * v594492 s) := by
      exact mul_le_mul_of_nonneg_right (by linarith only [lp,win.stages_ratio]) (by positivity)
    _ ≤ _ := by linarith only [mul_pos fp ht]

theorem total {D₁ D₂ : ℝ} (h₁ : D₁ ≤ s.J ^ 2 / 2) (h₂ : D₂ ≤ s.J ^ 2 / 2) :
    factor s * (D₁ + D₂ + credit s) ≤ s.J ^ 4 := by
  have jp := win.size.Jpos
  have h3 : credit s ≤ s.J ^ 2 := win.credit_bound.trans
    (le_self_pow₀ (by linarith only [win.large]) two_ne_zero)
  have h4 : 2 * s.lam ^ 2 ≤ s.J ^ 2 := (win.gap win.scale (by decide)).trans
    (le_self_pow₀ (by linarith only [win.large]) two_ne_zero)
  calc
    _ ≤ factor s * (2 * s.J ^ 2) := mul_le_mul_of_nonneg_left
      (by linarith only [h₁,h₂,h3]) win.factor_pos.le
    _ = 2 * factor s * s.J ^ 2 := by ring
    _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith only [win.factor_sq,h4]
    _ = _ := by ring

theorem grid_cost {R : ℕ} (hR : (R:ℝ) + 2 ≤ 4 * s.lam * v594492 s) :
    ((stages s:ℝ) + 1) * w023137 2000 (stages s) R (stages s) ≤
      factor s * (credit s * v594492 s ^ 13) := by
  have lp := win.positive
  have ht := win.pos
  have fp := win.factor_pos
  have step : (stages s:ℝ) ≤ v594492 s ^ 8 := by
    have hc : (w124642 (v594492 s) : ℝ) < v594492 s ^ 7 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hy := one_le_pow₀ win.one (n := 7)
    have hy' := mul_le_mul_of_nonneg_right (show 4 ≤ v594492 s by linarith only [win.big])
      (pow_nonneg ht.le 7)
    unfold stages
    push_cast
    rw [pow_succ' _ 7]
    linarith only [hc,hy,hy']
  have raw : w023137 2000 (stages s) R (stages s) ≤ 8000 * s.lam ^ 3 * v594492 s ^ 36 := by
    have hw := win.range R hR
    have lk := Real.log_le_self (show 0 ≤ 2 * (stages s : ℝ) by positivity)
    have lr := Real.log_le_self (show 0 ≤ 2 * (stages s : ℝ) * (R : ℝ) by positivity)
    unfold w023137
    calc
      _ ≤ 2000 * (stages s : ℝ)^3 * R^2 * (2 * (stages s:ℝ)) +
          2000 * ((stages s:ℝ) * R)^2 * (2 * (stages s:ℝ) * R) := by
        gcongr
      _ ≤ 2000 * (v594492 s ^ 8)^3 * (s.lam * v594492 s ^ 2)^2 * (2 * v594492 s ^ 8) +
          2000 * (v594492 s ^ 8 * (s.lam * v594492 s ^ 2))^2 *
          (2 * v594492 s ^ 8 * (s.lam * v594492 s ^ 2)) := by gcongr
      _ = 4000 * s.lam ^ 2 * v594492 s ^ 36 + 4000 * s.lam ^ 3 * v594492 s ^ 30 := by ring
      _ ≤ 4000 * s.lam ^ 3 * v594492 s ^ 36 + 4000 * s.lam ^ 3 * v594492 s ^ 36 := by
        have := win.one
        have : 1 ≤ s.lam := by linarith only [win.scale]
        gcongr <;> norm_num
      _ = _ := by ring
  have comp : 32000 * v594492 s ^ 36 ≤ v594492 s ^ 88 := by
    calc
      _ ≤ v594492 s * v594492 s ^ 36 := by gcongr; linarith only [win.big]
      _ ≤ _ := by rw [←pow_succ']; exact pow_le_pow_right₀ win.one (by decide)
  calc
    _ ≤ ((stages s:ℝ) + 1) * (8000 * s.lam ^ 3 * v594492 s ^ 36) := by gcongr
    _ ≤ ((stages s:ℝ) + 1) * (8000 * s.lam ^ 5 * v594492 s ^ 36) := by
      have : 1 ≤ s.lam := by linarith only [win.scale]
      gcongr; norm_num
    _ = ((stages s:ℝ) + 1) * s.lam * (8000 * s.lam ^ 4 * v594492 s ^ 36) := by ring
    _ ≤ 4 * factor s * (8000 * s.lam ^ 4 * v594492 s ^ 36) :=
      mul_le_mul_of_nonneg_right win.stages_ratio (by positivity)
    _ = (factor s * s.lam ^ 4) * (32000 * v594492 s ^ 36) := by ring
    _ ≤ (factor s * s.lam ^ 4) * v594492 s ^ 88 := by gcongr
    _ = _ := by unfold credit; ring

theorem charge_grid : credit s + credit s * v594492 s ^ 13 ≤ overhead s := by
  have ht := win.pos
  have lp := win.positive
  have u := mul_le_mul_of_nonneg_right win.ord (pow_nonneg ht.le 13)
  have v := one_le_pow₀ (n:=13) win.one
  unfold overhead
  linarith only [mul_le_mul_of_nonneg_left u win.credit_pos.le,
    mul_le_mul_of_nonneg_left v win.credit_pos.le]

theorem reserve_grid : overhead s + credit s ≤ toll s := by
  have ht := win.pos
  have lp := win.positive
  have u := mul_le_mul_of_nonneg_right win.ord (pow_nonneg ht.le 14)
  have v := one_le_pow₀ (n:=14) win.one
  unfold overhead toll
  linarith only [mul_le_mul_of_nonneg_left u win.credit_pos.le,
    mul_le_mul_of_nonneg_left v win.credit_pos.le]

end Window
end ErdosWoods.Three.Residue
