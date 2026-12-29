import Three.BeneluxOrders

/-!
# Lower bounds at positive second order

Set r = a/b, s = (a+1)/(b+1). The inequality (a+1) log s ≤ a log r
puts (r^n,s^n) below a power curve. A tangent gives a lower bound for
the lower form, uniform in n, with a cost that decays exponentially in a.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Reduced.Orders

private theorem logs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a+1) * Real.log ((a+1)/(b+1)) ≤ a * Real.log (a/b) := by
  have f := Real.log_le_sub_one_of_pos (show 0 < ((a+1)/(b+1))/(a/b) by positivity)
  have g := Real.log_le_sub_one_of_pos (show 0 < (a+1)/(b+1) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at f
  have e : a * (((a+1)/(b+1))/(a/b)-1) + ((a+1)/(b+1)-1) = 0 := by
    field_simp
    ring
  linarith only [e,g,mul_le_mul_of_nonneg_left f ha.le]

private theorem tangent {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (h : (a+1) * Real.log y ≤ a * Real.log x) :
    (a+1)*y ≤ a*x + 1 := by
  have f := Real.log_le_sub_one_of_pos (show 0 < x/y by positivity)
  have g := Real.log_le_sub_one_of_pos (show 0 < y⁻¹ by positivity)
  rw [Real.log_div hx.ne' hy.ne'] at f
  rw [Real.log_inv] at g
  have d : 0 ≤ a * (x/y-1) + (y⁻¹-1) := by
    linarith only [g,h,mul_le_mul_of_nonneg_left f ha.le]
  field_simp at d
  linarith only [d]

variable {a b n k : ℕ}

private theorem scaled {a b : ℕ} {c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    ((a:ℝ)+1) * (((a:ℝ)+1)/(b+1))^n ≤
      a * ((a:ℝ)/b)^n / c + c^a := by
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have q := mul_le_mul_of_nonneg_left (logs ap bp) (by positivity : 0 ≤ (n:ℝ))
  have h := tangent (x:=((a:ℝ)/b)^n / c^(a+1)) (y:=(((a:ℝ)+1)/(b+1))^n / c^a)
    (by positivity) (by positivity) ap (by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      simp only [Real.log_pow, Nat.cast_add, Nat.cast_one]
      linarith only [q])
  rw [pow_succ] at h
  field_simp at h ⊢
  linarith only [h]

/-- A bound for the normalized lower form, uniform in the first order. -/
theorem loss_bound (ha : 0 < a) (hb : 0 < b) :
    2^k - (((a:ℝ)+1)*(((a:ℝ)+1)/(2*a))^a)^k ≤ loss a b n k := by
  have h := scaled ha hb (c:=(((a:ℝ)+1)/(2*a))^k) (by positivity) n
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((a:ℝ)+1)^k)
  have e : ((a:ℝ)+1)^k * (a * ((a:ℝ)/b)^n / (((a:ℝ)+1)/(2*a))^k) =
      2^k * (a:ℝ)^(k+1) * ((a:ℝ)/b)^n := by
    rw [div_pow ((a:ℝ)+1),mul_pow,pow_succ (a:ℝ)]
    field_simp
  rw [mul_add,e,←pow_mul _ k a, Nat.mul_comm k a, pow_mul] at h'
  unfold loss raw
  push_cast
  rw [mul_pow _ _ k,pow_succ ((a:ℝ)+1)]
  linarith only [h']

theorem cost (ha : 4 ≤ a) :
    ((a:ℝ)+1)*(((a:ℝ)+1)/(2*a))^a ≤ 1 := by
  have e : (4:ℝ) ≤ a := by exact_mod_cast ha
  have h : ((a:ℝ)+1)/(2*a) ≤ 5/8 := by
    apply (div_le_iff₀ (by linarith : 0 < (2:ℝ)*a)).mpr
    linarith
  calc
    _ ≤ ((a:ℝ)+1)*(5/8)^a := by gcongr
    _ ≤ 1 := by
      clear e h
      induction a, ha using Nat.le_induction with
      | base => norm_num
      | succ a ha ih =>
        have f : (4:ℝ) ≤ a := by exact_mod_cast ha
        push_cast
        rw [pow_succ,←mul_assoc,mul_right_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) ih

theorem unit_loss (ha : 4 ≤ a) (hb : 0 < b) (hk : 0 < k) : 1 ≤ loss a b n k := by
  have h := loss_bound (k:=k) (n:=n) (show 0 < a by omega) hb
  have h₂ : (2:ℝ) ≤ 2^k := by simpa using
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  have h₁ := pow_le_one₀ (by positivity) (cost ha) (n:=k)
  linarith only [h,h₁,h₂]

#print axioms loss_bound
#print axioms unit_loss
end ErdosWoods.Three.Benelux.Reduced.Orders
