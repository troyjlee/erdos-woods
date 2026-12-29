import Three.BeneluxOrdersUpper

/-!
# Exponential gaps between small values of the upper form

The narrow intervals for W/Z alone do not rule out proportional orders.
Tracking U/V as well forces W/Z to decrease when the second order increases.
The resulting nonzero determinant of orders gives an exponential gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ErdosWoods.Three.Benelux.Reduced.Orders

variable {a b n k m j T : ℕ}

private theorem relative (ha : 0 < a) (lt : a < b) (nm : n ≤ m) (kj : k ≤ j) :
    raw a b m j * raw (a+1) (b+1) n k ≤
      raw a b n k * raw (a+1) (b+1) m j := by
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have ab : (a:ℝ) < b := by exact_mod_cast lt
  have bp := ap.trans ab
  have h : (a:ℝ)/b < ((a:ℝ)+1)/(b+1) := by field_simp; linarith
  have p : (a:ℝ)/(a+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have q : ((a:ℝ)/b)/(((a:ℝ)+1)/(b+1)) ≤ 1 := (div_le_one (by positivity)).mpr h.le
  have t := mul_le_mul
    (pow_le_pow_of_le_one (by positivity) p (Nat.succ_le_succ kj))
    (pow_le_pow_of_le_one (by positivity) q nm) (by positivity) (by positivity)
  unfold raw
  push_cast
  rw [div_pow,div_pow,div_pow _ _ (k+1),div_pow ((a:ℝ)/b) _ n,div_mul_div_comm,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)] at t
  exact t

private theorem narrow (ha : 0 < a) (lt : a < b) (kj : k < j)
    (h : Peak a b n k) (h' : Peak a b m j) : n < m := by
  by_contra! mn
  have f : 2 * raw (a+1) (b+1) n k ≤ raw (a+1) (b+1) m j := by
    unfold raw
    push_cast
    rw [←mul_assoc]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · have e : (2:ℝ) ≤ a+1 := by exact_mod_cast (show 2 ≤ a+1 by omega)
      exact le_trans (mul_le_mul_of_nonneg_right e (by positivity))
        (by rw [←pow_succ'];exact pow_le_pow_right₀ (by linarith) (by omega))
    · exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right lt.le 1)) mn
  have g : (2:ℝ) ≤ 2^j := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ j by omega)
  linarith only [f,h.above,h'.close,mul_le_mul_of_nonneg_right g (sub_nonneg.mpr h'.above.le)]

theorem Peak.decrease (ha : 0 < a) (lt : a < b) (kj : k < j)
    (h : Peak a b n k) (h' : Peak a b m j) :
    raw (a+1) (b+1) m j < raw (a+1) (b+1) n k := by
  have r := relative ha lt (narrow ha lt kj h h').le kj.le
  have e : (2:ℝ)*2^k ≤ 2^j := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) kj
  have f := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h'.above.le)
  have q := mul_lt_mul_of_pos_right (show
    6 * (2:ℝ)^k * (raw (a+1) (b+1) m j - 1) < 4 * raw a b m j from
      by linarith only [h'.right,f])
    (zero_lt_one.trans h.above)
  have p := mul_lt_mul_of_pos_right h.left (zero_lt_one.trans h'.above)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^k by positivity)
  linarith only [r,q,p]

private theorem log_raw (a b n k : ℕ) :
    Real.log (raw (a+1) (b+1) n k) =
      (k+1:ℝ) * Real.log (a+1) - (n:ℝ) * Real.log (((b:ℝ)+1)/(a+1)) := by
  unfold raw
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  push_cast
  ring

theorem Peak.spacing (ha : 0 < a) (lt : a < b) (kj : k < j)
    (h : Peak a b n k) (h' : Peak a b m j) :
    (2:ℝ)^k * Real.log (((b:ℝ)+1)/(a+1)) < 2 * (j+1) := by
  let d := Real.log (((b:ℝ)+1)/(a+1))
  let u := Real.log (raw (a+1) (b+1) n k)
  let v := Real.log (raw (a+1) (b+1) m j)
  have dp : 0 < d := Real.log_pos ((one_lt_div (by positivity)).mpr
    (by exact_mod_cast Nat.add_lt_add_right lt 1))
  have vp : 0 < v := Real.log_pos h'.above
  have vu : v < u := Real.log_lt_log (zero_lt_one.trans h'.above) (h.decrease ha lt kj h')
  have delta : (j+1:ℝ)*u - (k+1:ℝ)*v =
      ((m:ℝ)*(k+1) - (n:ℝ)*(j+1))*d := by
    unfold u v d
    rw [log_raw,log_raw]
    ring
  have det : n*(j+1) < m*(k+1) := by
    have j' : (k:ℝ)+1 < (j:ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right kj 1
    have z := mul_lt_mul_of_pos_right j' vp
    have e := mul_lt_mul_of_pos_left vu (show 0 < (j:ℝ)+1 by positivity)
    have l : 0 < ((m:ℝ)*(k+1) - (n:ℝ)*(j+1))*d := by linarith only [z,e,delta]
    have t := sub_pos.mp (pos_of_mul_pos_left l dp.le)
    exact_mod_cast t
  have det' : (n:ℝ)*(j+1)+1 ≤ (m:ℝ)*(k+1) := by exact_mod_cast det
  have step : d < (j+1:ℝ) * u := by
    linarith only [delta,mul_le_mul_of_nonneg_right det' dp.le,
      mul_pos (show 0 < (k:ℝ)+1 by positivity) vp]
  have h₁ := mul_lt_mul_of_pos_left step (show (0:ℝ) < 2^k by positivity)
  have h₂ : (2:ℝ)^k * u < 2 :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans h.above))
      (by positivity : (0:ℝ) ≤ 2^k)).trans_lt h.close
  change (2:ℝ)^k * d < _
  linarith only [h₁,mul_lt_mul_of_pos_left h₂ (by positivity : 0 < (j:ℝ)+1)]

/-- Exponential spacing, with only integer data in the statement. -/
theorem upper_spacing (ha : 0 < a) (lt : a < b)
    (ne : (a+1)^(n+(k+1)) ≠ (b+1)^n) (ne' : (a+1)^(m+(j+1)) ≠ (b+1)^m)
    (small : (upper_form a b n k).natAbs ≤ T) (small' : (upper_form a b m j).natAbs ≤ T)
    (large : 4*(T+1) ≤ 2^k) (kj : k < j) :
    n < m ∧ 2^k * (b-a) < 2*(j+1)*(b+1) := by
  have h := upper_peak ha lt ne small large
  have h' := upper_peak ha lt ne' small' (large.trans (Nat.pow_le_pow_right (by decide) kj.le))
  refine ⟨narrow ha lt kj h h',?_⟩
  have f := h.spacing ha lt kj h'
  have g := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((a:ℝ)+1)/(b+1) by positivity)
  rw [←inv_div ((a:ℝ)+1) (b+1), Real.log_inv] at f
  have u : (2:ℝ)^k * (1 - ((a:ℝ)+1)/(b+1)) < 2*(j+1) := by
    linarith only [f,mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 2^k)]
  have z : (2:ℝ)^k * (b-a:ℝ) < 2*(j+1)*(b+1) := by
    field_simp at u
    linarith only [u]
  rw [←Nat.cast_sub lt.le] at z
  exact_mod_cast z

#print axioms upper_spacing
end ErdosWoods.Three.Benelux.Reduced.Orders
