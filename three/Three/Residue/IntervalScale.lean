import Three.Residue.Scale

/-!
# Length and price of the two enlargements

The starting cutoff is the logarithm of the rounded base range.
The expense at stage j is measured in multiples of λ³t¹⁴. We can
charge twice the square of the step count without exceeding J.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def cutoff (s : Sc) := s.w637976 2 10
/-- This logarithmic moment cutoff only appears in setting up the initial seed. -/
def pulse (s : Sc) := 21 * cycles s
/-- Accuracy for the first row, which is reused at each extension. -/
def accuracy [v080436] (s : Sc) := (20 * cycles s * v594492 s ^ 4)⁻¹

/-- Row two is used only once. It consumes 98 percent of the budget.
Its starting tolerance is independent of the number of extensions.
The first row and the transfer errors share the remaining two percent. -/
def diagonalAcc [v080436] (s : Sc) := ((5:ℝ)/49 * v594492 s ^ 4)⁻¹

def initialAcc [v080436] (s : Sc) (j : ℕ) :=
  if j = 1 then accuracy s else diagonalAcc s

/-- Each repeated extension is evaluated more accurately than the initial tower. -/
def stepAccuracy [v080436] (s : Sc) := (200 * cycles s ^ 2 * v594492 s ^ 4)⁻¹

/-- Row zero is exact, so the initial accuracy is spent only linearly in the
number of extension steps, even at the second row. -/
def rowError [v080436] (s : Sc) (j : ℕ) :=
  if j = 0 then 0 else if j = 1 then 3 * accuracy s else 200 * cycles s * accuracy s
def toll [v080436] (s : Sc) := 3 * narrow s
def reserve [v080436] (s : Sc) := 4 * narrow s

/-- The diagonal seed in row two is used exactly once. The lower row
and every extension are paid for out of the smaller recurring allowance. -/
def extra [v080436] (s : Sc) (j : ℕ) : ℝ :=
  if j = 2 then cycles s ^ 3 * narrow s else 0

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem base :
    20 ≤ cutoff s ∧ cutoff s ≤ 10 * v594492 s ∧
      (2 * s.J ^ 10) ^ 5 * s.J ^ 20 ≤ s.v929462 2 10 := by
  have hJ : 32 ≤ s.J := by linarith only [h.big,h.size.tJ]
  have pos := h.size.Jpos
  have hi : 1 ≤ s.J ^ 80 := one_le_pow₀ (by linarith)
  have lo : s.J ^ 80 ≤ s.v929462 2 10 := Nat.le_ceil _
  have top : (s.v929462 2 10 : ℝ) ≤ s.J ^ 81 := by
    calc
      _ ≤ s.J ^ 80 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ 80 * 2 := by linarith
      _ ≤ s.J ^ 80 * s.J := by gcongr; exact h.large
      _ = s.J ^ 81 := (pow_succ _ _).symm
  change 20 ≤ Real.log _ ∧ Real.log _ ≤ _ ∧ _
  refine ⟨?_,?_,le_trans ?_ lo⟩
  · have l := Real.log_le_log (by positivity) lo
    rw [Real.log_pow,Nat.cast_ofNat] at l
    have j : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le pos).mpr
      (by linarith only [hJ,Real.exp_one_lt_d9])
    linarith only [l,j]
  · have l := Real.log_le_log (by linarith only [hi,lo]) top
    rw [Real.log_pow,Nat.cast_ofNat] at l
    have a : √(v594492 s) ≤ v594492 s := Real.sqrt_le_iff.mpr
      ⟨h.pos.le,by simpa only [sq] using le_mul_of_one_le_right h.pos.le h.one⟩
    nlinarith only [l,h.size.distance.trans a, sq_nonneg (Real.log s.J),Real.log_nonneg (h.one.trans h.size.tJ)]
  · have t : (2:ℝ)^5 ≤ s.J^10 :=
      (show (2:ℝ)^5 ≤ s.J by linarith only [hJ]).trans (le_self_pow₀ (by linarith) (by decide))
    rw [mul_pow]
    calc
      _ ≤ s.J ^ 10 * (s.J ^ 10) ^ 5 * s.J ^ 20 := by gcongr
      _ = s.J ^ 80 := by ring

theorem pulse_big : 4 * (10:ℝ)^6 ≤ pulse s := by
  have a := Real.log_le_log (pow_pos h.pos 99) h.size.height
  rw [Real.log_pow,Nat.cast_ofNat] at a
  unfold pulse cycles
  linarith only [a,h.size.large]

theorem pulse_pos : 0 < pulse s := lt_of_lt_of_le (by norm_num) h.pulse_big

theorem pulse_le : pulse s ≤ v594492 s := by
  have q := h.cycle_one
  refine le_trans ?_ h.size.window
  change 21 * cycles s ≤ 2 * 10^144 * cycles s ^ 72
  exact mul_le_mul (by norm_num) (le_self_pow₀ q (by decide)) (by linarith) (by norm_num)

theorem pulse_log : Real.log s.J ≤ pulse s := by
  unfold pulse cycles
  linarith only [Real.log_nonneg (h.one.trans h.size.tJ)]

theorem pulse_scale : 40 * Real.log s.lam ≤ pulse s := by
  have hJ := Real.log_le_log h.positive h.lJ
  unfold pulse cycles
  linarith only [hJ,Real.log_nonneg (h.one.trans h.size.tJ)]

theorem pulse_room {n : ℕ} (hn : n ≤ 40) : pulse s ^ n ≤ s.lam :=
  (pow_le_pow_left₀ h.pulse_pos.le h.pulse_le _).trans (h.room hn)

theorem epsilon : 0 < accuracy s := by
  have ht := h.pos
  have hz : 0 < cycles s := one_pos.trans_le h.cycle_one
  unfold accuracy
  positivity

theorem diagonal_eq : diagonalAcc s = 196 * cycles s * accuracy s := by
  have := h.pos
  have hz : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  rw [diagonalAcc,accuracy]
  field_simp
  norm_num

theorem diagonal_le : accuracy s ≤ diagonalAcc s :=
  by
    rw [h.diagonal_eq]
    exact le_mul_of_one_le_left h.epsilon.le (by linarith only [h.cycle_one])

theorem initial_lo (j : ℕ) : accuracy s ≤ initialAcc s j := by
  unfold initialAcc
  split
  · exact le_rfl
  · exact h.diagonal_le

theorem initial_hi (j : ℕ) : initialAcc s j ≤ diagonalAcc s := by
  unfold initialAcc
  split
  · exact h.diagonal_le
  · exact le_rfl

theorem step_pos : 0 < stepAccuracy s := by
  have := h.pos
  have hz : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  unfold stepAccuracy
  positivity

theorem step_cost : cycles s * (8 * stepAccuracy s) ≤ 4/5 * accuracy s := by
  have ht := h.pos
  have hz : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  rw [stepAccuracy,accuracy]
  field_simp
  norm_num

theorem row_nonneg (j : ℕ) : 0 ≤ rowError s j := by
  have p := h.epsilon
  have q : 0 < cycles s := zero_lt_one.trans_le h.cycle_one
  unfold rowError
  split_ifs <;> positivity

theorem error {j : ℕ} (_hj : j ≤ 2) : rowError s j ≤ 10 * w485201 s 4 := by
  have hz : 0 < cycles s := one_pos.trans_le h.cycle_one
  have hp := h.pos
  have hs := le_mul_of_one_le_left h.epsilon.le h.cycle_one
  refine le_trans (b := 200 * cycles s * accuracy s) ?_ (le_of_eq ?_)
  · unfold rowError
    split_ifs <;> linarith only [hs,h.epsilon]
  rw [w485201,inv_pow,accuracy]
  field_simp
  norm_num

theorem row_step {j r : ℕ} (hj : j+1 ≤ 2) (hr : (r:ℝ) ≤ cycles s) :
    initialAcc s (j+1) + accuracy s + r * (rowError s j + 8 * stepAccuracy s) ≤ rowError s (j + 1) := by
  have hs := le_mul_of_one_le_left h.epsilon.le h.cycle_one
  have h₁ := mul_le_mul_of_nonneg_right h.cycle_big h.epsilon.le
  have b := mul_le_mul_of_nonneg_right hr
    (add_nonneg (h.row_nonneg j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) h.step_pos.le))
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    norm_num [rowError, initialAcc] at b ⊢ <;>
      linarith only [b,h.step_cost,hs,h₁,h.epsilon,h.diagonal_eq]

theorem extra_nonneg (j : ℕ) : 0 ≤ extra s j := by
  have := h.narrow_pos
  have := h.cycle_one
  unfold extra
  split <;> positivity

theorem total_height {j : ℕ} (hj : j ≤ 2) :
    2 * cycles s ^ j * reserve s + extra s j ≤ (101/100 * cycles s ^ 3) * narrow s := by
  have hz := h.cycle_one
  have p : 0 < cycles s := zero_lt_one.trans_le hz
  have a : 800 * cycles s ^ j ≤ cycles s ^ 3 := by
    rw [pow_succ]
    calc
      _ ≤ 800 * cycles s ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hj) (by norm_num)
      _ ≤ cycles s ^ 2 * cycles s := by
        rw [mul_comm 800]
        exact mul_le_mul_of_nonneg_left (by linarith only [h.cycle_big]) (sq_nonneg _)
  have b := mul_le_mul_of_nonneg_right a h.narrow_pos.le
  have c := mul_nonneg (pow_nonneg p.le 3) h.narrow_pos.le
  unfold reserve extra
  split <;> linarith only [b,c]

theorem height_raw {n j : ℕ} (hj : j ≤ 2) (upper : s.lam ≤ 71/100 * v594492 s ^ n) :
    2 * cycles s ^ j * reserve s + extra s j ≤
      v594492 s ^ (3*n+14) * (22 * 10^23 * (2 * Real.log s.J + 4)^5) / 4 := by
  have ht := h.pos
  have hl := h.positive
  have hz := h.cycle_one
  refine (h.total_height hj).trans ?_
  unfold narrow
  calc
    _ ≤ (101/100 * cycles s ^ 3) * ((71/100 * v594492 s ^ n)^3 *
        (v594492 s ^ 14 * (15 * 10^23 * cycles s^2))) := by gcongr
    _ = (101/100 * (71/100)^3 * 15) * (v594492 s ^ (3*n+14) * 10^23 * cycles s^5) := by ring
    _ ≤ (22/4) * (v594492 s ^ (3*n+14) * 10^23 * cycles s^5) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by unfold cycles; ring

theorem height {j : ℕ} (hj : j ≤ 2) :
    2 * cycles s ^ j * reserve s + extra s j ≤ s.lam * s.J := by
  have c := (h.poly (a:=2) (j:=3) (by norm_num) (by decide)).trans
    (le_self_pow₀ h.one (by decide : 2 ≠ 0))
  have cap := h.coverage c
  linarith only [h.total_height hj,cap,mul_nonneg (pow_nonneg (zero_le_one.trans h.cycle_one) 3) h.narrow_pos.le]

theorem affordable {i z y : ℝ} (hi : 0 ≤ i) (hi' : i ≤ 2)
    (hz : 0 ≤ z) (hz' : z ≤ 2*s.J) (hy : y ≤ s.lam * s.J) :
    slopeCost s * i * z + y ≤ s.J ^ 2 / 2 := by
  have p := h.size.Jpos
  have hl := h.positive
  have large : 10 * s.lam ≤ s.J := by
    simpa only [pow_one] using h.gap (show 10 ≤ v594492 s by linarith only [h.big,h.tl]) (by decide : 1 < 3)
  have cost := h.cost
  have t : slopeCost s * i * z ≤ s.lam * 2 * (2 * s.J) := by gcongr;exact cost.2
  linarith only [t,hy,mul_le_mul_of_nonneg_right large p.le,
    mul_le_mul_of_nonneg_right h.positive.le p.le,
    mul_le_mul_of_nonneg_right h.scale p.le,sq_nonneg s.J]

theorem increment :
    toll s + slopeCost s * ((2:ℝ) * (cutoff s + 1)) ≤ reserve s := by
  have ht := h.pos
  have hl := h.positive
  have l : 2 * (cutoff s + 1) ≤ s.lam := by
    have a := h.absorb (show 164 ≤ v594492 s by linarith only [h.big]) (by decide : 1 < 40)
    rw [pow_one] at a
    linarith only [h.base.2.1,a,h.one]
  have y := mul_le_mul h.cost.2 l (by linarith only [h.base.1]) hl.le
  have z : s.lam * s.lam ≤ narrow s := by
    refine le_trans ?_ h.narrow_floor
    rw [←sq]
    exact (pow_le_pow_right₀ (by linarith only [h.scale]) (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_right (pow_nonneg hl.le _) (one_le_pow₀ h.one))
  unfold toll reserve
  linarith only [y,z]

end Window
end ErdosWoods.Three.Residue
