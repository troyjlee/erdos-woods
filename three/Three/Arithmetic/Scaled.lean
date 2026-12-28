import Three.Balance.Calculation

/-!
# Residue windows with a binary saving

Only the logarithmic factor in the terminal height estimate prevents us
from using the power 99 directly. We certify a binary offset at a chosen
lower bound for log t, and extend to larger t by exponential growth.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Arithmetic
open Real
variable {r l j H p a : ℕ} {J t : ℝ}

private theorem binary_window (bits L c e k : ℕ) (hl : 1000 ≤ L) (hk : k ≤ L)
    (hb : 2^bits*(c*10^e*(201*L)^k)*1000^L ≤ 2718^L)
    (ht : 0 < t) (wide : (L:ℝ) ≤ log t) {Z : ℝ} (hz : 0 ≤ Z) (hp : Z ≤ 201*log t) :
    2^bits * ((c:ℝ) * 10^e * Z^k) ≤ t := by
  have hl0 : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let x := log t / L
  have hx : 1 ≤ x := (one_le_div hl0).mpr wide
  have px : 0 ≤ x := zero_le_one.trans hx
  have hx' : (L:ℝ)*x = log t := mul_div_cancel₀ _ hl0.ne'
  have ex : 2718/1000*x ≤ exp x := by
    calc
      _ ≤ exp 1 * exp (x-1) := mul_le_mul (by linarith only [exp_one_gt_d9])
        (by simpa using add_one_le_exp (x-1)) px (exp_pos _).le
      _ = exp x := by rw [←exp_add,show 1+(x-1) = x by ring]
  have a : 2^bits * (c * (10:ℝ)^e * (201*L)^k) ≤ (2718/1000:ℝ)^L := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hb
  have b : Z ≤ 201*L*x := by rw [mul_assoc,hx']; exact hp
  calc
    _ ≤ 2^bits * ((c:ℝ) * 10^e * (201*L*x)^k) := by gcongr
    _ = 2^bits * ((c:ℝ) * 10^e * (201*(L:ℝ))^k) * x^k := by simp only [mul_pow,mul_assoc]
    _ ≤ (2718/1000:ℝ)^L * x^L :=
      mul_le_mul a (pow_le_pow_right₀ hx hk) (by positivity) (by positivity)
    _ = (2718/1000*x)^L := (mul_pow _ _ _).symm
    _ ≤ exp x ^ L := by gcongr
    _ = t := by rw [← exp_nat_mul,hx',exp_log ht]

theorem scaled_window (bits L : ℕ) (hl : 1000 ≤ L)
    (hb : 2^bits*(2*10^144*(201*L)^72)*1000^L ≤ 2718^L)
    (ht : 0 < t) (wide : (L:ℝ) ≤ log t) {Z : ℝ} (hz : 0 ≤ Z) (hp : Z ≤ 201*log t) :
    2^bits * (2 * 10^144 * Z^72) ≤ t :=
  binary_window bits L 2 144 72 hl (by omega) hb ht wide hz hp

theorem scaledHeight (bits L : ℕ) (hl : 1450 ≤ L)
    (hb : 2^bits*(32*10^119*(201*L)^60)*1000^L ≤ 2718^L)
    (wide : 1000*L*100 ≤ 693*H)
    (small : (a * r^p)^100 ≤ 2^j) (sum : j+l*p*100 = H*3)
    (hi : (2:ℝ)^H ≤ 2^bits * J) :
    ∃ t, Residue.Scaled J t ∧ (a:ℝ) * ((↑(r*2^l : ℕ)):ℝ)^p ≤ t^3 := by
  have lp := log_le_log (by positivity) hi
  rw [log_pow] at lp
  let t := exp (log (2^bits*J) / 100)
  have ht : 0 < t := exp_pos _
  have pj : 0 < 2^bits * J := lt_of_lt_of_le (by positivity) hi
  have pj' := pos_of_mul_pos_right pj (by positivity)
  have hj : t^100 = 2^bits * J := by
    dsimp [t]
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0),exp_log pj]
  have htL : (L:ℝ) ≤ log t := by
    dsimp [t]
    rw [log_exp]
    have h : (1000:ℝ)*L*100 ≤ 693*H := by exact_mod_cast wide
    have h' : (693:ℝ)/1000 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [h,lp,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  have hl0 : 1000 ≤ L := by omega
  have hl' : (1000:ℝ) ≤ log t := (by exact_mod_cast hl0 : (1000:ℝ) ≤ L).trans htL
  have hx : 1 ≤ t := by linarith only [hl',log_le_sub_one_of_pos ht]
  have bitsLe : (2:ℝ)^bits ≤ t := by
    have u := binary_window bits L 32 119 60 hl0 (by omega) hb ht htL (show (0:ℝ) ≤ 1 by norm_num)
      (by linarith only [hl'])
    exact (le_mul_of_one_le_right (by positivity) (by norm_num)).trans u
  have htJ : t^99 ≤ J := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^bits)
    rw [←hj,pow_succ' t 99]
    exact mul_le_mul_of_nonneg_right bitsLe (by positivity)
  have j1 : 1 ≤ J := (one_le_pow₀ hx).trans htJ
  have p1 : 1 ≤ 2 * log J + 4 := by linarith only [log_nonneg j1]
  have hb1 : (1:ℝ) ≤ 2^bits := one_le_pow₀ (by norm_num)
  have hp : 2 * log J + 4 ≤ 201 * log t := by
    have ha := log_le_log pj' ((le_mul_of_one_le_left pj'.le hb1).trans_eq hj.symm)
    rw [log_pow] at ha
    push_cast at ha
    linarith only [ha,hl']
  have c := binary_window bits L 32 119 60 hl0 (by omega) hb ht htL (zero_le_one.trans p1) hp
  have c' : 2 * 10^144 * (2 * log J + 4)^72 ≤ t := by
    have w := scaled_window 0 1450 (by decide) (by decide +kernel) ht
      ((by exact_mod_cast hl : (1450:ℝ) ≤ L).trans htL) (zero_le_one.trans p1) hp
    simpa only [pow_zero, one_mul] using w
  have fee : t^99 * (32 * 10^119 * (2*log J+4)^60) ≤ J := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^bits)
    rw [mul_left_comm,←hj,pow_succ]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  refine ⟨t,⟨⟨ht,hl',htJ,c',?_⟩,fee⟩,
    Balance.residual (by decide) small sum ht hj hi⟩
  refine le_sqrt_of_sq_le (le_trans ?_ c')
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ p1 (by decide)) (by positivity) (by positivity)

#print axioms scaledHeight
end ErdosWoods.Three.Arithmetic
