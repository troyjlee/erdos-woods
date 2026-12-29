import Three.BeneluxTightStep
import Three.BeneluxTripleLoss
import Three.BeneluxTripleProduct
import Three.BeneluxInitial

/-!
# Decreases forced by near saturation

For a triple with caps 2, 3, 7 the forward weights may be taken to be
21, 14, 6 out of 42. The square–cube estimate forces every position to
have a decreasing prime. Such primes must be distinct, since their
squares divide the corresponding smaller entries.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem size {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    2^29 ≤ y := by
  have hy : 2 < y := by
    by_contra! low
    have := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩))
    omega
  by_contra! low
  rcases obstruction lt hy (same 0 (by decide)).symm.subset
    (same 2 (by decide)).symm.subset with l|r
  · exact l.not_ge ((initial_bound hx lt (same 0 (by decide)) (same 1 (by decide))
      (by omega)).trans (min_le_left _ _))
  · exact r.not_ge ((initial_bound (by omega : 0 < x+1) (by omega : x+1 < y+1)
      (same 1 (by decide)) (same 2 (by decide)) (by omega)).trans (min_le_right _ _))

/-- A power comparison that avoids real logarithms. -/
theorem conflict {x y a b c h j k L : ℕ}
    (high : 2^L ≤ y)
    (lower : y^h ≤ 2^j*x^k) (upper : x^a < 2^b*y^c) (pk : 0 < k)
    (order : c*k ≤ h*a) (budget : j*a+b*k ≤ L*(h*a-c*k)) : False := by
  apply (Nat.pow_lt_pow_left upper pk.ne').not_ge
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(j*a))
  calc
    2^(j*a)*(2^b*y^c)^k = 2^(j*a+b*k)*y^(c*k) := by
      rw [mul_pow, ←pow_mul, ←pow_mul, ←mul_assoc, ←pow_add]
    _ ≤ (2^L)^(h*a-c*k)*y^(c*k) := by
      rw [←pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) budget)
    _ ≤ y^(h*a-c*k)*y^(c*k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _)
    _ = (y^h)^a := by rw [←pow_add, Nat.sub_add_cancel order,pow_mul]
    _ ≤ (2^j*x^k)^a := Nat.pow_le_pow_left lower _
    _ = 2^(j*a)*(x^a)^k := by rw [mul_pow, ←pow_mul, ←pow_mul, mul_comm k a, pow_mul x]

theorem reorder {x y i j k : ℕ}
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (x+i).gcd (y+i) * (x+j).gcd (y+j) * (x+k).gcd (y+k) =
      x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) := by
  rcases (show (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp only [Nat.add_zero,mul_comm,mul_assoc,mul_left_comm]

theorem product {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    (x+i).gcd (y+i) * (x+j).gcd (y+j) * (x+k).gcd (y+k) < 2*y := by
  rw [reorder hi hj hk ij jk ik]
  exact (triple_product hx lt).trans_le
    (Nat.mul_le_mul_right y (by split <;> decide : (if 2 ∣ y then 2 else 1) ≤ 2))

private theorem drop {x y i g f : ℕ}
    (high : 2^29 ≤ y) (lower : y^3 ≤ 2^12*x^4)
    (small : (x+i).gcd (y+i) * g * f < 2*y) (rest : y^20 ≤ g^42 * f^42) :
    ¬ x+i ∣ y+i := by
  intro div
  rw [Nat.gcd_eq_left div] at small
  have upper : x^42 < 2^42*y^22 := by
    apply (Nat.mul_lt_mul_right (by positivity : 0 < y^20)).mp
    calc
      x^42*y^20 ≤ (x+i)^42*(g^42*f^42) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) rest
      _ = ((x+i)*g*f)^42 := by rw [mul_pow,mul_pow, mul_assoc]
      _ < (2*y)^42 := Nat.pow_lt_pow_left small (by decide)
      _ = 2^42*y^22*y^20 := by rw [mul_pow,mul_assoc, ←pow_add]
  exact conflict high lower upper (by decide) (by decide) (by decide)

theorem descents {x y i j k : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^29 ≤ y)
    (lower : y^3 ≤ 2^12*x^4)
    (small : (x+i).gcd (y+i) * (x+j).gcd (y+j) * (x+k).gcd (y+k) < 2*y)
    (a : (y+i)^21 ∣ (x+i)^42) (b : (y+j)^14 ∣ (x+j)^42)
    (c : (y+k)^6 ∣ (x+k)^42) :
    (¬ x+i ∣ y+i) ∧ (¬ x+j ∣ y+j) ∧ (¬ x+k ∣ y+k) := by
  have py := hx.trans lt
  have h1 := (Nat.pow_le_pow_left (by omega : y ≤ y+i) 21).trans
    (weighted_gcd (by omega) (by decide) a)
  have h2 := (Nat.pow_le_pow_left (by omega : y ≤ y+j) 14).trans
    (weighted_gcd (by omega) (by decide) b)
  have h3 := (Nat.pow_le_pow_left (by omega : y ≤ y+k) 6).trans
    (weighted_gcd (by omega) (by decide) c)
  refine ⟨drop high lower small ?_, drop high lower
    (g:=(x+i).gcd (y+i)) (f:=(x+k).gcd (y+k)) ?_ ?_, drop high lower
    (g:=(x+i).gcd (y+i)) (f:=(x+j).gcd (y+j)) ?_ ?_⟩
  · simpa only [←pow_add] using Nat.mul_le_mul h2 h3
  · rwa [mul_comm ((x+j).gcd _)]
  · have h := Nat.mul_le_mul h1 h3
    rw [←pow_add] at h
    exact (Nat.pow_le_pow_right py (by decide)).trans h
  · rwa [mul_assoc, mul_comm ((x+k).gcd _)]
  · have h := Nat.mul_le_mul h1 h2
    rw [←pow_add] at h
    exact (Nat.pow_le_pow_right py (by decide)).trans h

theorem witness {x y i w n : ℕ} (hx : 0 < x)
    (same : (x+i).primeFactors = (y+i).primeFactors) (miss : ¬ x+i ∣ y+i)
    (le : w ≤ n) (cap : (y+i)^w ∣ (x+i)^n) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ x+i ∧ p^(n-w)*y^w ≤ ((x+i).gcd (y+i))^n := by
  let a := x+i
  let b := y+i
  have ha : 0 < a := by unfold a; omega
  have ne : a / a.gcd b ≠ 1 := by
    intro h
    have u := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    rw [h, mul_one] at u
    exact miss (show a ∣ b from u ▸ Nat.gcd_dvd_right a b)
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
  have pa := d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))
  have pb := Nat.dvd_of_mem_primeFactors (same.subset (Nat.mem_primeFactors.mpr ⟨hp,pa,ha.ne'⟩))
  have square : p^2 ∣ a := by
    have h := Nat.mul_dvd_mul (Nat.dvd_gcd pa pb) d
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), ←sq] at h
  refine ⟨p,hp,square,?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : y ≤ y+i) _)).trans
    (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left b ha)) (weighted_loss_dvd ha le cap d pb))

theorem distinct {x i j p q : ℕ} (hi : i < 3) (hj : j < 3) (ij : i ≠ j)
    (prime : p.Prime) (pd : p^2 ∣ x+i) (qd : q^2 ∣ x+j) : p ≠ q := by
  rintro rfl
  have h := Nat.pow_le_pow_left prime.two_le 2
  rcases lt_or_gt_of_ne ij with a|a
  · have := Nat.le_of_dvd (by omega : 0 < x+j-(x+i)) (Nat.dvd_sub qd pd)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < x+i-(x+j)) (Nat.dvd_sub pd qd)
    omega

private theorem pair_cost {p q : ℕ} (P : p.Prime) (Q : q.Prime) (ne : p ≠ q) :
    6 ≤ p*q := by
  rcases (show 2 ≤ p ∧ 3 ≤ q ∨ 3 ≤ p ∧ 2 ≤ q by
      have := P.two_le; have := Q.two_le; omega) with ⟨a,b⟩|⟨a,b⟩ <;>
    exact Nat.mul_le_mul a b

theorem costs {p q r : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (pq : p ≠ q) (qr : q ≠ r) (pr : p ≠ r) :
    30 ≤ p*q*r ∧ 6 ≤ q*r ∧ 2 ≤ r := by
  have aux {a : ℕ} (pa : a.Prime) : a = 2 ∨ a = 3 ∨ 5 ≤ a := by
    have ne : a ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pa
    have := pa.two_le
    omega
  have pair := pair_cost Q R qr
  refine ⟨?_,pair,R.two_le⟩
  rcases (show 5 ≤ p ∨ 5 ≤ q ∨ 5 ≤ r by
      have := aux P; have := aux Q; have := aux R; omega) with a|a|a
  · rw [mul_assoc]; exact Nat.mul_le_mul a pair
  · rw [mul_comm p q, mul_assoc]; exact Nat.mul_le_mul a (pair_cost P R pr)
  · exact Nat.mul_le_mul (pair_cost P Q pq) a

/-- Distinct decreases have costs with exponents 21, 28 and 36. -/
theorem cost_floor {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    2^129*y^41 ≤ ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^42 ∧ y^3 ≤ 2^12*x^4 ∧
      (¬ x+i ∣ y+i) ∧ (¬ x+j ∣ y+j) ∧ (¬ x+k ∣ y+k) := by
  have high := size hx lt same
  have lower := square_cube hx lt (by omega) hi hj ij sq cube
  have small := product hx lt hi hj hk ij jk ik
  have a := pow_dvd_pow_of_dvd sq 21
  have b := pow_dvd_pow_of_dvd cube 14
  have c := pow_dvd_pow_of_dvd seven 6
  rw [←pow_mul] at a b c
  have d := descents hx lt high lower small a b c
  refine ⟨?_,lower,d⟩
  obtain ⟨p,P,pd,pa⟩ := witness hx (same i hi) d.1 (by decide) a
  obtain ⟨q,Q,qd,qb⟩ := witness hx (same j hj) d.2.1 (by decide) b
  obtain ⟨r,R,rd,rc⟩ := witness hx (same k hk) d.2.2 (by decide) c
  obtain ⟨t,u,v⟩ := costs P Q R (distinct hi hj ij P pd qd)
    (distinct hj hk jk Q qd rd) (distinct hi hk ik P pd rd)
  have bill : 2^129 ≤ p^21*q^28*r^36 := by
    calc
      _ ≤ 30^21*6^7*2^8 := by decide
      _ ≤ (p*q*r)^21*(q*r)^7*r^8 := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left t _) (Nat.pow_le_pow_left u _))
        (Nat.pow_le_pow_left v _)
      _ = _ := by ring
  calc
    _ ≤ (p^21*q^28*r^36)*y^41 := Nat.mul_le_mul_right _ bill
    _ = p^21*y^21*(q^28*y^14)*(r^36*y^6) := by
      rw [show 41 = 21+14+6 by decide, pow_add,pow_add]; ac_rfl
    _ ≤ _ := by
      rw [mul_pow,mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul pa qb) rc

theorem height {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7) :
    2^87 < y ∧ y^3 ≤ 2^12*x^4 ∧
      (¬ x+i ∣ y+i) ∧ (¬ x+j ∣ y+j) ∧ (¬ x+k ∣ y+k) := by
  obtain ⟨floor,rest⟩ := cost_floor hx lt same hi hj hk ij jk ik sq cube seven
  have small := product hx lt hi hj hk ij jk ik
  refine ⟨?_,rest⟩
  apply (Nat.mul_lt_mul_left (by decide : 0 < 2^42)).mp
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (hx.trans lt) : 0 < y^41)).mp
  calc
    _ = 2^129*y^41 := by rw [←pow_add]
    _ ≤ _ := floor
    _ < (2*y)^42 := Nat.pow_lt_pow_left small (by decide)
    _ = 2^42*y*y^41 := by rw [mul_pow,mul_assoc,←pow_succ']

#print axioms height
end ErdosWoods.Three.Benelux.Tight
