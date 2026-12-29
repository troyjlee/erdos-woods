import Three.BeneluxOrdersFinite
import Three.BeneluxOrdersUpper

/-!
# Exponential precision forces a large abc defect

A large successful upper order with unequal powers in the second
column gives the primitive equation (W-Z) + Z = W. Its radical is
at most (W-Z)(a+1), while W grows at most exponentially in k with
an explicit rate depending only on a.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Reduced.Orders

variable {a b n k T : ℕ}

/-- An upper bound for the number of bits per order. -/
def rate (a : ℕ) :=
  let L := (a+1).log2+1
  L * ((a+2)*(1+2*L)+2)

theorem rate_pos (a : ℕ) : 0 < rate a := by unfold rate; dsimp; positivity

private theorem height (lt : a < b) (kp : 0 < k)
    (above : 1 < raw (a+1) (b+1) n k) :
    (a+1)^(n+(k+1)) ≤ 2^(rate a * k) := by
  let L := (a+1).log2+1
  have mono : raw (a+1) (b+1) n k ≤ raw (a+1) (a+1+1) n k := by
    unfold raw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right lt 1)) n) (by positivity)
  have h := ratio_n (a:=a) (b:=a+1) (n:=n) (k:=k) (T:=0)
    (Nat.lt_succ_self a) (by simpa using (above.le.trans mono))
  have e : n < (a+2)*(1+(k+1)*L) := by simpa [L, show (1:ℕ).log2 = 0 by decide] using h
  have z : 1+(k+1)*L ≤ (1+2*L)*k := by
    have hk := Nat.mul_le_mul_right L (show k+1 ≤ 2*k by omega)
    linarith only [hk,kp]
  have bound : n+(k+1) ≤ ((a+2)*(1+2*L)+2)*k := by
    linarith only [e,Nat.mul_le_mul_left (a+2) z,kp]
  calc
    _ ≤ (2^L)^(n+(k+1)) := Nat.pow_le_pow_left Nat.lt_log2_self.le _
    _ ≤ (2^L)^(((a+2)*(1+2*L)+2)*k) := Nat.pow_le_pow_right (by positivity) bound
    _ = _ := by rw [←pow_mul,←mul_assoc]; rfl

private theorem small_rad {d Z W X Y m n : ℕ} (dp : 0 < d) (xp : 0 < X)
    (yp : 0 < Y) (same : X.primeFactors = Y.primeFactors)
    (wd : W ∣ X^m) (zd : Z ∣ Y^n) :
    (d*Z*W).primeFactors.prod id ≤ d*X := by
  have sub : (d*Z*W).primeFactors ⊆ (d*X).primeFactors := by
    intro p mem
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,by positivity⟩
    rcases pr.dvd_mul.mp dv with h|h
    · rcases pr.dvd_mul.mp h with i|i
      · exact dvd_mul_of_dvd_left i _
      have t := Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow (i.trans zd),yp.ne'⟩
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (same.symm.subset t)) _
    · exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow (h.trans wd)) _
  exact Nat.le_of_dvd (by positivity)
    ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _))

private theorem precision (h : Peak a b n k) :
    let W := low ((a+1)^(n+(k+1))) ((b+1)^n)
    let Z := den (a+1) (b+1) n k
    Z < W ∧ 2^k*(W-Z) < 2*Z := by
  let W := low ((a+1)^(n+(k+1))) ((b+1)^n)
  let Z := den (a+1) (b+1) n k
  let r := raw (a+1) (b+1) n k
  have hz : (0:ℝ) < Z := by exact_mod_cast (den_pos (a:=a+1) (n:=n) (k:=k) (Nat.succ_pos b))
  have mul : r * Z = (W:ℝ) := raw_mul (Nat.succ_pos b)
  have lt : Z < W := by
    have t : (Z:ℝ) < W := by rw [←mul];exact lt_mul_of_one_lt_left hz h.above
    exact_mod_cast t
  refine ⟨lt,?_⟩
  have t : (2:ℝ)^k * ((W:ℝ)-Z) < 2*Z := by
    rw [←mul,←sub_one_mul,←mul_assoc]
    exact mul_lt_mul_of_pos_right h.close hz
  rw [←Nat.cast_sub lt.le] at t
  exact_mod_cast t

/-- Absorb the factor 2X into half the available precision. -/
private theorem defect {R W X A : ℕ} (near : 2^k*R < 2*X*W)
    (cost : (2*X)^2 ≤ 2^k) (height : W ≤ 2^(A*k)) (ap : 0 < A) :
    R^(2*A) < W^(2*A-1) := by
  have t : R^2 * 2^k < W^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    calc
      _ = (2^k*R)^2 := by ring
      _ < (2*X*W)^2 := Nat.pow_lt_pow_left near (by decide)
      _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_right _ cost
  apply Nat.lt_of_mul_lt_mul_right (a:=W)
  calc
    _ ≤ R^(2*A) * 2^(A*k) := Nat.mul_le_mul_left _ height
    _ = (R^2 * 2^k)^A := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm k A]
    _ < (W^2)^A := Nat.pow_lt_pow_left t ap.ne'
    _ = _ := by rw [←pow_mul,←pow_succ,Nat.sub_add_cancel (by omega)]

/-- A large upper success gives a primitive sum with both an explicit
lower bound on its size and an explicit power saving on its radical. -/
theorem upper_exception (ha : 0 < a) (lt : a < b)
    (same : (a+1).primeFactors = (b+1).primeFactors)
    (ne : (a+1)^(n+(k+1)) ≠ (b+1)^n) (small : (upper_form a b n k).natAbs ≤ T)
    (large : 4*(T+1) ≤ 2^k) (bits : 2*((a+1).log2+2) ≤ k) :
    ∃ d Z W : ℕ, 0 < d ∧ 0 < Z ∧ d+Z=W ∧ d.Coprime Z ∧ 2^k < 2*W ∧
      ((d*Z*W).primeFactors.prod id)^(2*rate a) < W^(2*rate a-1) := by
  let W := low ((a+1)^(n+(k+1))) ((b+1)^n)
  let Z := den (a+1) (b+1) n k
  have peak := upper_peak ha lt ne small large
  have pp : Z < W ∧ 2^k*(W-Z) < 2*Z := precision peak
  have zp : 0 < Z := den_pos (Nat.succ_pos b)
  have dp : 0 < W-Z := Nat.sub_pos_of_lt pp.1
  have sum := Nat.sub_add_cancel pp.1.le
  have cop : (W-Z).Coprime Z := Nat.coprime_add_self_left.mp (by
    rw [sum]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by positivity)))
  have near := pp.2.trans (Nat.mul_lt_mul_of_pos_left pp.1 (by decide))
  refine ⟨W-Z,Z,W,dp,zp,sum,cop,(Nat.le_mul_of_pos_right _ dp).trans_lt near,?_⟩
  have rad := small_rad (Z:=Z) (W:=W) (m:=n+(k+1)) (n:=n)
    dp (Nat.succ_pos a) (Nat.succ_pos b) same (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have cost : (2*(a+1))^2 ≤ 2^k := by
    have t : 2*(a+1) ≤ 2^((a+1).log2+2) := by
      rw [pow_succ' _ ((a+1).log2+1)]
      exact Nat.mul_le_mul_left 2 Nat.lt_log2_self.le
    refine (Nat.pow_le_pow_left t 2).trans ?_
    rw [←pow_mul,mul_comm _ 2]
    exact Nat.pow_le_pow_right (by decide) bits
  apply defect (X:=a+1) _ cost _ (rate_pos a)
  · calc
      _ ≤ 2^k*((W-Z)*(a+1)) := Nat.mul_le_mul_left _ rad
      _ = 2^k*(W-Z)*(a+1) := (mul_assoc _ _ _).symm
      _ < 2*W*(a+1) := Nat.mul_lt_mul_of_pos_right near (Nat.succ_pos a)
      _ = 2*(a+1)*W := mul_right_comm _ _ _
  · exact (Nat.div_le_self _ _).trans (height lt (by omega) peak.above)

#print axioms upper_exception

end ErdosWoods.Three.Benelux.Reduced.Orders
