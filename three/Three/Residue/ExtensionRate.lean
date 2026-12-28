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

def stages [v080436] (s : Sc) : ℕ := shortCount (v594492 s) + 2
def factor [v080436] (s : Sc) : ℝ :=
  (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam
def overhead [v080436] (s : Sc) : ℝ := 2 * narrow s

namespace Window
variable [v080436] {s : Sc} (win : Window s)
include win

theorem steps : (stages s : ℝ) ≤ s.lam :=
  shortCount_le win.big (win.room (by decide))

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
  rw [shortSum_coe]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (shortCount (v594492 s))]

theorem factor_pos : 0 < factor s := by
  have hp := mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) (stages s))
    zero_lt_one) win.positive
  linarith only [hp,win.stages_ratio]

theorem factor_sq : factor s ≤ s.lam ^ 2 := by
  unfold factor
  rw [shortSum_coe, sq]
  have q := win.steps
  unfold stages at q
  push_cast at q
  have p := win.positive
  exact mul_le_mul (by linarith only [q,Nat.cast_nonneg (α:=ℝ) (shortCount (v594492 s))])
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
    factor s * (D₁ + D₂ + narrow s) ≤ s.J ^ 3 := by
  have jp := win.size.Jpos
  have h3 : narrow s ≤ s.J ^ 2 := by linarith only [win.narrow_small,sq_nonneg s.J]
  have h4 : 2 * s.lam ^ 2 ≤ s.J := win.gap win.ord (by decide)
  calc
    _ ≤ factor s * (2 * s.J ^ 2) := mul_le_mul_of_nonneg_left
      (by linarith only [h₁,h₂,h3]) win.factor_pos.le
    _ = 2 * factor s * s.J ^ 2 := by ring
    _ ≤ s.J * s.J ^ 2 := by gcongr; linarith only [win.factor_sq,h4]
    _ = _ := by ring

theorem grid_cost {R : ℕ} (hR : (R:ℝ) + 2 ≤ 4 * s.lam * v594492 s) :
    ((stages s:ℝ) + 1) * w023137 2000 (stages s) R (stages s) ≤
      factor s * (narrow s * v594492 s ^ 0) := by
  have lp := win.positive
  have ht := win.pos
  have fp := win.factor_pos
  have step : (stages s:ℝ) ≤ v594492 s ^ 8 := by
    have hc : (shortCount (v594492 s) : ℝ) < v594492 s ^ 7 + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ v594492 s ^ 5 / 256)).trans_le
        (add_le_add_left ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 256)).trans
          (pow_le_pow_right₀ win.one (by decide : 5 ≤ 7))) 1)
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
  have comp : 32000 * v594492 s ^ 36 ≤ s.lam * v594492 s ^ 14 := by
    rw [show (36:ℕ) = 22+14 by decide, pow_add, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (win.absorb (by linarith only [win.big]) (by decide)) (pow_nonneg win.pos.le _)
  calc
    _ ≤ ((stages s:ℝ) + 1) * (8000 * s.lam ^ 3 * v594492 s ^ 36) := by gcongr
    _ = ((stages s:ℝ) + 1) * s.lam * (8000 * s.lam ^ 2 * v594492 s ^ 36) := by ring
    _ ≤ 4 * factor s * (8000 * s.lam ^ 2 * v594492 s ^ 36) :=
      mul_le_mul_of_nonneg_right win.stages_ratio (by positivity)
    _ = (factor s * s.lam ^ 2) * (32000 * v594492 s ^ 36) := by ring
    _ ≤ (factor s * s.lam ^ 2) * (s.lam * v594492 s ^ 14) := by gcongr
    _ = factor s * (s.lam ^ 3 * v594492 s ^ 14) := by ring
    _ ≤ _ := by
      rw [pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left win.narrow_floor (by positivity)

omit win in
theorem charge_grid : narrow s + narrow s * v594492 s ^ 0 ≤ overhead s := by
  unfold overhead
  rw [pow_zero]
  exact le_of_eq (by ring)

omit win in
theorem reserve_grid : overhead s + narrow s ≤ toll s := by
  unfold overhead toll
  exact le_of_eq (by ring)

end Window
end ErdosWoods.Three.Residue
