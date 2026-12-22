import OrdersWave

/-!
# A finite cosine polynomial concentrated near the integers
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Phase
open Real Finset
open scoped Classical

variable {ι : Type} {m : ℕ} {R δ z x y t : ℝ}

def pulse (m : ℕ) (x : ℝ) : ℂ :=
  ((wave x + 1)^2 / (4*wave x)) ^ m

theorem wave_real (x : ℝ) : (wave x).re = Real.cos (2*π*x) := by
  rw [wave, Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]

theorem norm_pulse (x : ℝ) :
    ‖pulse m x‖ = ((1 + Real.cos (2*π*x)) / 2)^m := by
  rw [pulse,norm_pow,norm_div,norm_pow,norm_mul,wave_norm,←Complex.normSq_eq_norm_sq,
    Complex.normSq_add,Complex.normSq_eq_norm_sq,wave_norm]
  norm_num [wave_real]
  congr 1
  ring

theorem pulse_le (x : ℝ) : ‖pulse m x‖ ≤ 1 := by
  rw [norm_pulse]
  exact pow_le_one₀ (by linarith [neg_one_le_cos (2*π*x)])
    (by linarith [cos_le_one (2*π*x)])

theorem decay (hx : δ ≤ |x - (round x:ℝ)|) (hd : 0 ≤ δ) :
    ‖pulse m x‖ ≤ exp (-4*m*δ^2) := by
  let y := x-(round x:ℝ)
  have he : pulse m x = pulse m y := by simp [pulse,y,wave_sub,wave_int]
  have hy : |y| ≤ 1/2 := abs_sub_round x
  have hπ := pi_pos
  have ht : |2*π*y| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*π)]
  have h := cos_le_one_sub_mul_cos_sq ht
  rw [show 2/π^2 * (2*π*y)^2 = 8*y^2 by field_simp; ring] at h
  rw [he,norm_pulse,show -4*m*δ^2 = (m:ℝ)*(-4*δ^2) by ring,exp_nat_mul]
  apply pow_le_pow_left₀ (by linarith [neg_one_le_cos (2*π*y)])
  have h' : δ^2 ≤ y^2 := (pow_le_pow_left₀ hd hx 2).trans_eq (sq_abs y)
  linarith only [h,h',add_one_le_exp (-4*δ^2)]

abbrev Mode (m : ℕ) := Fin (2*m+1)
def center (m : ℕ) : Mode m := ⟨m,by omega⟩
def weight (i : Mode m) : ℂ := (↑((2*m).choose i.val) : ℂ) / 4^m

theorem center_lower (m : ℕ) :
    1/(2*m+1:ℝ) ≤ ‖weight (center m)‖ := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [weight,norm_div,norm_pow,Complex.norm_natCast]
  norm_num [center]
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  simpa [Nat.centralBinom] using (show (4:ℝ)^m ≤ (2*m+1)*(Nat.centralBinom m:ℝ) by exact_mod_cast h)

theorem pulse_sum (x : ℝ) :
    pulse m x = ∑ i : Mode m, weight i * wave (((i.val:ℝ)-m)*x) := by
  rw [pulse,div_pow,mul_pow,←pow_mul,add_pow,← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,weight,sub_mul,wave_sub,wave_nat,wave_nat]
  ring

#print axioms pulse_sum
#print axioms decay
end ErdosWoods.Comparison.Orders.Tree.Phase
