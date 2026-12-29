import Three.BeneluxHolder
import Three.BeneluxDependent

/-!
# The upper exterior form on matched pairs

For k positive, a zero would force the first reduced ratio to
be an integer less than two. A matched pair with that ratio must
be in the known square family.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Reduced

private theorem increasing {a b m n : ℕ} (ha : 0 < a) (lt : a < b) (mn : n < m) :
    low (a^m) (b^n) * high ((a+1)^m) ((b+1)^n) <
      low ((a+1)^m) ((b+1)^n) * high (a^m) (b^n) := by
  have hb := ha.trans lt
  have step : a*(b+1) ≤ (a+1)*b := by nlinarith
  have h : a^m*(b+1)^n < (a+1)^m*b^n := by
    rw [←Nat.sub_add_cancel mn.le,pow_add a,pow_add (a+1),mul_assoc,mul_assoc,
      ←mul_pow,←mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by omega))
      (Nat.pow_le_pow_left step n) (by positivity)
  apply Nat.lt_of_mul_lt_mul_left
    (a:=(a^m).gcd (b^n) * ((a+1)^m).gcd ((b+1)^n))
  rw [mul_mul_mul_comm,low_mul,high_mul,
    mul_comm (low ((a+1)^m) ((b+1)^n)),mul_mul_mul_comm,high_mul,low_mul,mul_comm (b^n)]
  exact h

private theorem small_ratio {U V W Z k : ℕ} (hk : 0 < k)
    (lt : U*Z < W*V) (eq : (U:ℤ)*Z - 2^k*W*V + (-2)^k*V*Z = 0) :
    U < 2*V := by
  have p : (2:ℤ) ≤ 2^k := by exact_mod_cast (show 2 ≤ (2:ℕ)^k from
    Nat.le_self_pow hk.ne' 2)
  have q : (-2:ℤ)^k ≤ 2^k := by
    have : (-2:ℤ)^k ≤ ↑((-2:ℤ)^k).natAbs := Int.le_natAbs
    simpa [Int.natAbs_pow] using this
  have t : (U:ℤ)*Z < W*V := by exact_mod_cast lt
  have f := mul_lt_mul_of_pos_left t (show (0:ℤ) < 2^k by positivity)
  have g := mul_le_mul_of_nonneg_right q (show (0:ℤ) ≤ V*Z by positivity)
  by_contra! h
  have lo : (2:ℤ)*V ≤ U := by exact_mod_cast h
  have high := mul_nonneg (sub_nonneg.mpr p)
    (show (0:ℤ) ≤ U*Z by positivity)
  have base := mul_le_mul_of_nonneg_right lo (show (0:ℤ) ≤ Z by positivity)
  linarith only [eq,f,g,high,mul_le_mul_of_nonneg_left base (show (0:ℤ) ≤ 2^k by positivity)]

theorem upper_zero_eq {a b n k : ℕ} (ha : 1 < a) (lt : a < b) (pos : 0 < n+k)
    (zero : upper_form a b n k = 0) : a^(n+(k+1)) = b^n := by
  have hk : 0 < k := by
    by_contra! h
    have e : k=0 := by omega
    subst k
    have neg := lower_negative (n:=n) (k:=0) ha lt pos
    unfold upper_form at zero
    unfold lower_form at neg
    simp only [pow_zero,one_mul] at zero neg
    linarith only [zero,neg]
  let m := n+(k+1)
  have sm := small_ratio hk (increasing (m:=m) (n:=n) (by omega) lt (by omega)) zero
  have r := Nat.mul_lt_mul_of_pos_left sm
    (Nat.gcd_pos_of_pos_left (b^n) (pow_pos (by omega : 0 < a) m))
  rw [low_mul,mul_left_comm _ 2,high_mul] at r
  have pa : 0 < a := by omega
  exact Nat.eq_of_dvd_of_lt_two_mul (pow_pos pa _).ne' (upper_zero lt zero).1 r

/-- A small upper expression alone suffices on matching pairs, even
if its value is zero. -/
theorem upper_size {a b n k : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors) (right : (a+1).primeFactors = (b+1).primeFactors)
    (pos : 0 < n+k) (small : (upper_form a b n k).natAbs ≤ oddRad b^2) :
    (fresh a b).gcd (b+2) ≤ oddRad b := by
  by_cases zero : upper_form a b n k = 0
  · have eq := upper_zero_eq ha lt pos zero
    have h := dependent_bound (x:=a) (y:=b) (i:=0) (by omega) lt left right
      (by decide) (.inl (by omega)) eq
    have pf : 0 < fresh a b := Nat.pos_of_dvd_of_pos
      ((dvd_mul_left _ _).trans (gap_dvd a b)) (Nat.sub_pos_of_lt lt)
    exact (Nat.gcd_le_left _ pf).trans (h.trans (min_le_left _ _))
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr zero) (upper_square lt n k)).trans small)

#print axioms upper_zero_eq
#print axioms upper_size

end ErdosWoods.Three.Benelux.Reduced
