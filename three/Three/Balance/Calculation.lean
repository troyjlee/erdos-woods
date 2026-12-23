import Three.Residue.Sizes

/-!
# Small certificates for the arithmetic scale

For Q = r·2^l the term 2^(p l C) cancels from the large power
comparison. Only the integer inequality for the mantissa r remains.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2400
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Balance
open Real
variable {C r l j H p a : ℕ} {J t : ℝ}

theorem residual (pos : 0 < C)
    (small : (a * r^p)^C ≤ 2^j)
    (sum : j + l*p*C = H*3) (ht : 0 < t) (hj : t^C = J)
    (hi : (2:ℝ)^H ≤ J) : (a:ℝ) * ((↑(r*2^l : ℕ)):ℝ)^p ≤ t^3 := by
  have sm : ((a:ℝ) * r^p)^C ≤ 2^j := by exact_mod_cast small
  apply le_of_pow_le_pow_left₀ pos.ne' (by positivity)
  calc
    _ = ((a:ℝ) * r^p)^C * 2^(l*p*C) := by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow _ _ p,←mul_assoc,
        mul_pow,←pow_mul,←pow_mul,mul_assoc l p C]
    _ ≤ (2:ℝ)^j * 2^(l*p*C) := mul_le_mul_of_nonneg_right sm (by positivity)
    _ = ((2:ℝ)^H)^3 := by rw [←pow_add,←pow_mul,sum]
    _ ≤ J^3 := pow_le_pow_left₀ (by positivity) hi _
    _ = (t^3)^C := by rw [←hj,←pow_mul,←pow_mul,mul_comm C]

theorem window_bound (ht : 0 < t) (hl : 1600 ≤ log t)
    {Z : ℝ} (hz : 0 ≤ Z) (hp : Z ≤ 2400 * log t) :
    2 * 10 ^ 144 * Z ^ 72 ≤ t := by
  let x := log t / 1600
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have px : 0 ≤ x := zero_le_one.trans hx
  have ex : 5/2*x ≤ exp x := by
    calc
      _ ≤ exp 1 * exp (x-1) := mul_le_mul (by linarith only [exp_one_gt_d9])
        (by simpa using add_one_le_exp (x-1)) px (exp_pos _).le
      _ = exp x := by rw [←exp_add,show 1+(x-1) = x by ring]
  have ht' : exp x ^ 1600 = t := by
    rw [← exp_nat_mul, show (↑(1600 : ℕ) : ℝ) * x = log t by dsimp [x]; ring, exp_log ht]
  have a : 2 * (10:ℝ)^144 * 3840000^72 ≤ (5/2:ℝ)^1600 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2 * (10:ℕ)^144 * 3840000^72 * 2^1600 ≤ 5^1600 by decide +kernel)
  have b : Z ≤ 3840000*x := by dsimp [x]; linarith
  calc
    _ ≤ 2 * 10 ^ 144 * (3840000*x)^72 := by gcongr
    _ = (2 * 10 ^ 144 * 3840000^72) * x^72 := by simp only [mul_pow,mul_assoc]
    _ ≤ (5/2:ℝ)^1600 * x^1600 :=
      mul_le_mul a (pow_le_pow_right₀ hx (by decide)) (by positivity) (by positivity)
    _ = (5/2*x)^1600 := (mul_pow _ _ _).symm
    _ ≤ exp x ^ 1600 := by gcongr
    _ = t := ht'

theorem sizes (hp : 0 < C) (hu : C ≤ 1141) (ht : 0 < t)
    (hl : 1600 ≤ log t) (hj : t^C = J) : Residue.SizesAt C J t := by
  have hlog : log J = C * log t := by rw [← hj,log_pow]
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hp
  have hc' : (C:ℝ) ≤ 1141 := by exact_mod_cast hu
  have p : 1 ≤ 2*log J + 4 := by
    rw [hlog]
    nlinarith only [hc,hl]
  have a : 2*log J + 4 ≤ 2400 * log t := by
    rw [hlog]
    nlinarith only [hc',hl]
  have c := window_bound ht (by linarith only [hl]) (zero_le_one.trans p) a
  refine ⟨ht,by linarith only [hl],hj.le,c,le_sqrt_of_sq_le (le_trans ?_ c)⟩
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ p (by decide)) (by positivity) (by positivity)

theorem chooseHeight (hp : 0 < C) (hu : C ≤ 1141) (wide : 160000*C ≤ 69*H)
    (small : (a * r^p)^C ≤ 2^j) (sum : j+l*p*C = H*3)
    (hi : (2:ℝ)^H ≤ J) :
    ∃ t, Residue.SizesAt C J t ∧ (a:ℝ) * ((↑(r*2^l : ℕ)):ℝ)^p ≤ t^3 := by
  have lp := log_le_log (by positivity) hi
  rw [log_pow] at lp
  let t := exp (log J / C)
  have ht : 0 < t := exp_pos _
  have pj : 0 < J := lt_of_lt_of_le (by positivity) hi
  have pc : 0 < (C:ℝ) := Nat.cast_pos.mpr hp
  have hj : t^C = J := by
    dsimp [t]
    rw [← exp_nat_mul,mul_div_cancel₀ _ pc.ne',exp_log pj]
  have hl : 1600 ≤ log t := by
    dsimp [t]
    rw [log_exp, le_div_iff₀ pc]
    have h : (160000:ℝ)*C ≤ 69*H := by exact_mod_cast wide
    have h' : (69:ℝ)/100 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [h,lp,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  exact ⟨t, sizes hp hu ht hl hj,residual hp small sum ht hj hi⟩

#print axioms chooseHeight
end ErdosWoods.Three.Balance
