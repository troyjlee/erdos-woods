import Three.BeneluxHolder

/-!
# Dependence on the orders in the two size tests

For fixed second order the reduced denominators grow by divisibility.
For second order zero, the normalized absolute values grow strictly too.
No hypothesis on the prime supports is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ErdosWoods.Three.Benelux.Reduced.Orders

def den (a b n k : ℕ) := high (a^(n+(k+1))) (b^n)
noncomputable def raw (a b n k : ℕ) : ℝ := (a:ℝ)^(k+1) * ((a:ℝ)/b)^n
noncomputable def loss (a b n k : ℕ) : ℝ := 2^k * (raw a b n k + 1) - raw (a+1) (b+1) n k

variable {a b m n k : ℕ}

theorem den_pos (hb : 0 < b) : 0 < den a b n k := by
  unfold den
  exact Nat.pos_of_mul_pos_left (by rw [high_mul]; exact pow_pos hb n :
    0 < (a^(n+(k+1))).gcd (b^n) * high (a^(n+(k+1))) (b^n))

theorem den_factor (ha : 0 < a) (hb : 0 < b) (p : ℕ) :
    (den a b n k).factorization p =
      n * (b.factorization p - a.factorization p) - (k+1) * a.factorization p := by
  unfold den high
  rw [Nat.factorization_div (Nat.gcd_dvd_right _ _),
    Nat.factorization_gcd (pow_pos ha _).ne' (pow_pos hb _).ne',
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.mul_sub,add_mul]
  omega

theorem den_dvd (ha : 0 < a) (hb : 0 < b) (hmn : m ≤ n) :
    den a b m k ∣ den a b n k := by
  rw [← Nat.factorization_le_iff_dvd (den_pos hb).ne' (den_pos hb).ne']
  intro p
  rw [den_factor ha hb,den_factor ha hb]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hmn) _

theorem first_dvd (ha : 0 < a) (hb : 0 < b) (h : k < n) :
    den a b 1 0 ^ n ∣ den a b n k := by
  rw [← Nat.factorization_le_iff_dvd (pow_pos (den_pos hb) n).ne' (den_pos hb).ne',
    Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul,den_factor ha hb,den_factor ha hb,
    zero_add,one_mul,one_mul,Nat.mul_sub]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _

theorem raw_mul (hb : 0 < b) :
    raw a b n k * den a b n k = (low (a^(n+(k+1))) (b^n) : ℝ) := by
  have eq : a^(n+(k+1)) * den a b n k =
      low (a^(n+(k+1))) (b^n) * b^n := by
    unfold den
    calc
      _ = (a^(n+(k+1))).gcd (b^n) * low (a^(n+(k+1))) (b^n) *
            high (a^(n+(k+1))) (b^n) := by rw [low_mul]
      _ = _ := by rw [mul_comm ((a^(n+(k+1))).gcd (b^n)),mul_assoc,high_mul]
  unfold raw
  rw [div_pow,←mul_div_assoc,mul_comm ((a:ℝ)^(k+1)),←pow_add,div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  exact_mod_cast eq

theorem lower_eq (hb : 0 < b) :
    -(lower_form a b n k : ℝ) =
      (den a b n k : ℝ) * den (a+1) (b+1) n k * loss a b n k := by
  unfold lower_form
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  rw [←raw_mul hb, ←raw_mul (Nat.succ_pos b)]
  unfold loss den
  ring

theorem upper_eq (hb : 0 < b) :
    (upper_form a b n k : ℝ) =
      (den a b n k : ℝ) * den (a+1) (b+1) n k *
      (raw a b n k - 2^k * raw (a+1) (b+1) n k + (-2)^k) := by
  unfold upper_form
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
    Int.cast_neg]
  rw [←raw_mul hb, ←raw_mul (Nat.succ_pos b)]
  unfold den
  ring

theorem raw_step (hb : 0 < b) :
    raw a b n k - raw a b (n+1) k =
      ((b:ℝ)-a) * a^k * ((a:ℝ)/b)^(n+1) := by
  unfold raw
  rw [pow_succ (a:ℝ),pow_succ _ n]
  field_simp

theorem loss_step (hb : 0 < b) :
    loss a b (n+1) k - loss a b n k = ((b:ℝ)-a) *
      (((a:ℝ)+1)^k * (((a:ℝ)+1)/(b+1))^(n+1) - (2*a)^k * ((a:ℝ)/b)^(n+1)) := by
  unfold loss
  have f := raw_step (a:=a) (n:=n) (k:=k) hb
  have g := raw_step (a:=a+1) (n:=n) (k:=k) (Nat.succ_pos b)
  push_cast at g
  rw [mul_pow]
  linear_combination g - 2^k * f

theorem loss_strict (lt : a < b) : StrictMono (fun n => loss a b n 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply sub_pos.mp
  rw [loss_step (by omega),pow_zero,pow_zero,one_mul,one_mul]
  have e : (a:ℝ) < b := by exact_mod_cast lt
  have hb : 0 < b := by omega
  refine mul_pos (sub_pos.mpr e) (sub_pos.mpr (pow_lt_pow_left₀ ?_ (by positivity) (by omega)))
  field_simp
  linarith

theorem lower_strict (lt : a < b) (ha : 0 < a) :
    StrictMono (fun n => (lower_form a b n 0).natAbs) := by
  intro m n h
  have hb : 0 < b := by omega
  have step : loss a b m 0 < loss a b n 0 := loss_strict lt h
  have nn : 0 ≤ loss a b m 0 := by
    have hm := (loss_strict lt).monotone (Nat.zero_le m)
    simpa [loss,raw] using hm
  have p := den_pos (a:=a) (n:=m) (k:=0) hb
  have q := den_pos (a:=a+1) (n:=m) (k:=0) (Nat.succ_pos b)
  have d := Nat.le_of_dvd (den_pos (n:=n) hb) (den_dvd (k:=0) ha hb h.le)
  have e := Nat.le_of_dvd (den_pos (n:=n) (Nat.succ_pos b))
    (den_dvd (k:=0) (Nat.succ_pos a) (Nat.succ_pos b) h.le)
  have small : 0 ≤ -(lower_form a b m 0 : ℝ) := by
    rw [lower_eq hb]
    positivity
  have big : -(lower_form a b m 0 : ℝ) < -(lower_form a b n 0 : ℝ) := by
    rw [lower_eq hb, lower_eq hb]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left step (by positivity))
      (mul_le_mul_of_nonneg_right (by gcongr) (nn.trans step.le))
  have small' : (lower_form a b m 0) ≤ 0 := by exact_mod_cast neg_nonneg.mp small
  have big' : lower_form a b n 0 < lower_form a b m 0 := by exact_mod_cast neg_lt_neg_iff.mp big
  simp only
  omega

theorem opposite (a b n : ℕ) : upper_form a b n 0 = -lower_form a b n 0 := by
  unfold upper_form lower_form
  simp only [pow_zero,one_mul]
  ring

theorem upper_strict (lt : a < b) (ha : 0 < a) :
    StrictMono (fun n => (upper_form a b n 0).natAbs) := by
  simpa only [opposite,Int.natAbs_neg] using lower_strict lt ha

#print axioms lower_strict
#print axioms upper_strict
#print axioms first_dvd

end ErdosWoods.Three.Benelux.Reduced.Orders
