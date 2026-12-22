module

public import Grid.Comparison.SixIntegralPivot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The order-two measured loss

The loss of the second copy of the first band is the positive part
of a tent. Cutting it off where the tent vanishes gives precisely the
logarithmic expression `measuredCost`, including when the cutoff falls
strictly inside the band.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Real Set

def tent (e z : ℝ) : ℝ := max 0 (1-e*|z/6-1|)

theorem continuous_tent (e : ℝ) : Continuous (tent e) := by
  unfold tent
  fun_prop

theorem pivot_height (z : ℝ) : 2*pivot 0 z = 1 - |z/6-1| := by
  rcases le_total z 6 with h | h
  · rw [pivot_left (by norm_num; exact h), abs_of_nonpos (by linarith : z/6-1 ≤ 0)]
    ring
  · rw [pivot_right (by norm_num; exact h), abs_of_nonneg (by linarith : 0 ≤ z/6-1)]
    push_cast
    ring

theorem tent_deficit (e z : ℝ) :
    2*e*pivot 0 z - min (2*e*pivot 0 z) (e-1) = tent e z := by
  have eq : 2*e*pivot 0 z - (e-1) = 1-e*|z/6-1| := by
    rw [show 2*e*pivot 0 z = e*(2*pivot 0 z) by ring,pivot_height]
    ring
  unfold tent
  rw [← eq]
  rcases le_total (2*e*pivot 0 z) (e-1) with h|h
  · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

theorem tent_left {e d z : ℝ} (he : 0 ≤ e) (hd : e*d ≤ 6)
    (hz : z ∈ Icc (6-d) 6) :
    tent e z = 1-e+(e/6)*z := by
  have h := mul_le_mul_of_nonneg_left hz.1 he
  unfold tent
  rw [abs_of_nonpos (by linarith [hz.2] : z/6-1 ≤ 0),max_eq_right (by linarith)]
  ring

theorem tent_right {e d z : ℝ} (he : 0 ≤ e) (hd : e*d ≤ 6)
    (hz : z ∈ Icc 6 (6+d)) :
    tent e z = 1+e+(-e/6)*z := by
  have h := mul_le_mul_of_nonneg_left hz.2 he
  unfold tent
  rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ z/6-1),max_eq_right (by linarith)]
  ring

theorem tent_outside {e d z : ℝ} (he : 0 ≤ e) (hd : 6 ≤ e*d)
    (hz : z ≤ 6-d ∨ 6+d ≤ z) : tent e z = 0 := by
  have h : d ≤ 6 * |z/6-1| := by
    rcases hz with hz | hz
    · linarith [neg_le_abs (z/6-1)]
    · linarith [le_abs_self (z/6-1)]
  exact max_eq_left (by linarith [mul_le_mul_of_nonneg_left h he])

theorem tent_formula {d e : ℝ} (hd : 0 ≤ d) (hu : d < 6) (he : 0 ≤ e)
    (hc : e*d ≤ 6) :
    weightIntegral (tent e) (6-d) (6+d) =
      (1-e)*(1/(6-d)-1/6)+(1+e)*(1/6-1/(6+d)) + (e/6)*log (36/(36-d*d)) := by
  have hp : 0 < 6-d := by linarith
  have hl : 6-d ≤ 6 := by linarith
  have hr : 6 ≤ 6+d := by linarith
  have h6 : (0:ℝ) < 6 := by norm_num
  have hm := h6.trans_le hr
  have left : weightIntegral (tent e) (6-d) 6 =
      weightIntegral (fun z => 1-e+(e/6)*z) (6-d) 6 :=
    weightIntegral_congr hl fun _ hz => tent_left he hc hz
  have right : weightIntegral (tent e) 6 (6+d) =
      weightIntegral (fun z => 1+e+(-e/6)*z) 6 (6+d) :=
    weightIntegral_congr hr fun _ hz => tent_right he hc hz
  rw [weightIntegral_split (continuous_tent e) hp hl hr,left,right,
    weightIntegral_affine hp hl,weightIntegral_affine h6 hr,
    show (36:ℝ) = 6*6 by norm_num, show 6*6-d*d = (6-d)*(6+d) by ring,
    log_div h6.ne' hp.ne',log_div hm.ne' h6.ne',
    log_div (mul_pos h6 h6).ne' (mul_pos hp hm).ne',
    log_mul hp.ne' hm.ne',log_mul h6.ne' h6.ne']
  ring

theorem tent_clip {w e : ℝ} (hw : w < 6) (he : 0 < e) :
    weightIntegral (tent e) (6-w) (6+w) =
      weightIntegral (tent e) (6-min w (6/e)) (6+min w (6/e)) := by
  rcases le_total w (6/e) with le | le
  · rw [min_eq_left le]
  rw [min_eq_right le]
  let d := 6/e
  have hd : 0 < d := by dsimp [d]; positivity
  have eq : 6 ≤ e*d := by dsimp [d]; rw [mul_div_cancel₀ _ he.ne']
  have low : 6-w ≤ 6-d := by change d ≤ w at le; linarith
  have high : 6+d ≤ 6+w := by change d ≤ w at le; linarith
  have left : weightIntegral (tent e) (6-w) (6-d) = 0 := by
    rw [weightIntegral_congr (g := fun _ => 0) low
      (fun _ hz => tent_outside he.le eq (.inl hz.2)), weightIntegral_const (by linarith) low,
      zero_mul]
  have right : weightIntegral (tent e) (6+d) (6+w) = 0 := by
    rw [weightIntegral_congr (g := fun _ => 0) high
      (fun _ hz => tent_outside he.le eq (.inr hz.1)), weightIntegral_const (by linarith) high,
      zero_mul]
  rw [weightIntegral_split (continuous_tent e) (by linarith) low (by linarith : 6-d ≤ 6+w),
    weightIntegral_split (continuous_tent e) (by linarith) (by linarith : 6-d ≤ 6+d) high,
    left,right,add_zero,zero_add]

theorem weightIntegral_tent (s : Size) {e : ℕ} (he : 0 < e) :
    weightIntegral (tent e) (6-s.width) (6+s.width) = measuredCost s e := by
  have pe : 0 < (e:ℝ) := by exact_mod_cast he
  obtain ⟨lo,hi⟩ := s.width_real
  let d := min (s.width:ℝ) (6/e)
  have pos : 0 ≤ d := le_min lo.le (by positivity)
  have upper : d < 6 := (min_le_left _ _).trans_lt hi
  have h : (e:ℝ)*d ≤ 6 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) pe.le).trans_eq (mul_div_cancel₀ _ pe.ne')
  rw [tent_clip hi pe,tent_formula pos upper pe.le h]
  unfold measuredCost radius linearPart vol mainRatio
  push_cast
  rfl

theorem weightIntegral_deficit (s : Size) {e : ℕ} (he : 0 < e) :
    weightIntegral (fun z => 2*e*pivot 0 z - min (2*e*pivot 0 z) (e-1:ℝ))
      (6-s.width) (6+s.width) = measuredCost s e := by
  simp_rw [tent_deficit]
  exact weightIntegral_tent s he

end ErdosWoods.Comparison.Four.Spectral
