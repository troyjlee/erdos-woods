import Three.Residue.Scale

/-!
# Length and price of the two enlargements

The starting cutoff is the logarithm of the rounded base range.
The expense at stage j is measured in multiples of λ⁶. We can
charge twice the square of the step count without exceeding J.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

def cutoff (s : Sc) := s.w637976 2 10
def cycles (s : Sc) := 2 * Real.log s.J + 4
def accuracy [v080436] (s : Sc) := (100 * cycles s ^ 2 * v594492 s ^ 5)⁻¹
def toll [v080436] (s : Sc) := s.lam ^ 5 * v594492 s ^ 24

namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem base :
    20 ≤ cutoff s ∧ cutoff s ≤ 81 * v594492 s ∧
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
    linarith only [l,h.size.logJ]
  · have t : (2:ℝ)^5 ≤ s.J^10 :=
      (show (2:ℝ)^5 ≤ s.J by linarith only [hJ]).trans (le_self_pow₀ (by linarith) (by decide))
    rw [mul_pow]
    calc
      _ ≤ s.J ^ 10 * (s.J ^ 10) ^ 5 * s.J ^ 20 := by gcongr
      _ = s.J ^ 80 := by ring

theorem cycle_one : 1 ≤ cycles s := by
  unfold cycles
  linarith only [Real.log_nonneg (h.one.trans h.size.tJ)]

theorem epsilon : 0 < accuracy s := by
  have ht := h.pos
  have hz : 0 < cycles s := one_pos.trans_le h.cycle_one
  unfold accuracy
  positivity

theorem error {j : ℕ} (hj : j ≤ 2) :
    5 * cycles s ^ j * (2 * accuracy s) ≤ w485201 s 5 := by
  have ht := h.pos
  have hz : 0 < cycles s := one_pos.trans_le h.cycle_one
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.cycle_one hj) (by norm_num : (0:ℝ) ≤ 5))
    (mul_nonneg (by norm_num) h.epsilon.le)).trans ?_
  rw [w485201,inv_pow,accuracy]
  field_simp
  norm_num

theorem height {j : ℕ} (hj : j ≤ 2) :
    2 * cycles s ^ j * s.lam ^ 6 ≤ s.J := by
  have p : 0 ≤ cycles s ^ 2 := sq_nonneg _
  have d : 5 * cycles s ^ 2 ≤ √(v594492 s) := h.size.distance
  have a : √(v594492 s) ≤ v594492 s := Real.sqrt_le_iff.mpr
    ⟨h.pos.le,by simpa only [sq] using le_mul_of_one_le_right h.pos.le h.one⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_right₀ h.cycle_one hj,p,d,a])
    (pow_nonneg h.positive.le _)) h.margin

theorem affordable {i z y : ℝ} (hi : 0 ≤ i) (hi' : i ≤ 2)
    (hz : 0 ≤ z) (hz' : z ≤ 2*s.J) (hy : y ≤ s.J) :
    v739766 s * i * z + y ≤ s.J ^ 2 / 2 := by
  have p := h.size.Jpos
  have hl := h.positive
  have large : 10 * s.lam ≤ s.J := by
    simpa only [pow_one] using h.gap (show 10 ≤ s.lam by linarith only [h.big,h.tl]) (by decide : 1 < 6)
  have cost := h.cost
  have t : v739766 s * i * z ≤ s.lam * 2 * (2 * s.J) := by gcongr;exact cost.2
  linarith only [t,hy,mul_le_mul_of_nonneg_right large p.le,
    mul_le_mul_of_nonneg_right h.positive.le p.le,
    mul_le_mul_of_nonneg_right h.scale p.le,sq_nonneg s.J]

theorem increment :
    toll s + v739766 s * ((2:ℝ) * (cutoff s + 1)) ≤ s.lam ^ 6 := by
  have ht := h.pos
  have hl := h.positive
  have large : 2 * v594492 s ^ 24 ≤ s.lam := h.absorb h.ord (by decide)
  have l : 2 * (cutoff s + 1) ≤ s.lam := by
    have a := h.absorb (show 164 ≤ v594492 s by linarith only [h.big]) (by decide : 1 < 189)
    rw [pow_one] at a
    linarith only [h.base.2.1,a,h.one]
  have y := mul_le_mul h.cost.2 l (by linarith only [h.base.1]) hl.le
  have z : 2 * s.lam ^ 2 ≤ s.lam ^ 6 := by
    calc
      _ ≤ s.lam ^ 4 * s.lam ^ 2 := by
        gcongr
        exact h.scale.trans (le_self_pow₀ (by linarith only [h.scale]) (by decide))
      _ = _ := by ring
  unfold toll
  linarith only [y,z,mul_le_mul_of_nonneg_left large (pow_nonneg hl.le 5)]

end Window
end ErdosWoods.Three.Residue
