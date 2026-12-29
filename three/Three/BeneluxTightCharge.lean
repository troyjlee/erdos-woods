import Three.BeneluxTightLoss
import Three.BeneluxJoint

/-!
# Saving the surplus from the other two prime decreases

The two decreases can cost more than the factor of two in the
three-column product bound. Keeping this surplus rules out a reverse
cap even when the exponents in the comparison are exactly equal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem charge {g f u y n w r s a b d : ℕ} (py : 0 < y) (pn : 0 < n)
    (total : w+r+s=n) (bill : 2^(n+d) ≤ a*b)
    (small : g*f*u < 2*y) (h₁ : a*y^r ≤ f^n) (h₂ : b*y^s ≤ u^n) :
    2^d*g^n < y^w := by
  apply (Nat.mul_lt_mul_right (by positivity : 0 < 2^n*y^(r+s))).mp
  calc
    _ = g^n*(2^(n+d)*y^(r+s)) := by rw [pow_add (2:ℕ)]; ac_rfl
    _ ≤ g^n*((a*b)*y^(r+s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bill)
    _ = g^n*(a*y^r)*(b*y^s) := by rw [pow_add]; ac_rfl
    _ ≤ g^n*f^n*u^n := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂
    _ < (2*y)^n := by rw [←mul_pow,←mul_pow]; exact Nat.pow_lt_pow_left small pn.ne'
    _ = y^w*(2^n*y^(r+s)) := by
      rw [mul_pow,mul_left_comm (y^w),←pow_add,←add_assoc,total]

theorem brake {x y a c d h j k L : ℕ}
    (high : 2^L ≤ y) (lower : y^h ≤ 2^j*x^k)
    (pk : 0 < k) (order : c*k ≤ h*a)
    (budget : j*a ≤ d*k + L*(h*a-c*k))
    (upper : 2^d*x^a < y^c) : False := by
  apply (Nat.pow_lt_pow_left upper pk.ne').not_ge
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^(j*a))
  calc
    2^(j*a)*(y^c)^k ≤ 2^(d*k + L*(h*a-c*k))*y^(c*k) := by
      rw [←pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) budget)
    _ = 2^(d*k)*((2^L)^(h*a-c*k)*y^(c*k)) := by rw [pow_add,←pow_mul,mul_assoc]
    _ ≤ 2^(d*k)*(y^(h*a-c*k)*y^(c*k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left high _))
    _ = 2^(d*k)*(y^h)^a := by rw [←pow_add,Nat.sub_add_cancel order,pow_mul y]
    _ ≤ 2^(d*k)*(2^j*x^k)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)
    _ = 2^(j*a)*(2^d*x^a)^k := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,mul_comm k a,mul_left_comm]

theorem prohibit {x y i n e m w d h j k L c : ℕ} (hx : 0 < x)
    (he : 0 < e) (hm : 0 < m) (ef : 1 < e*m)
    (cap : y+i ∣ (x+i)^e)
    (lim : 2^d*((x+i).gcd (y+i))^n < y^w)
    (high : 2^L ≤ y) (lower : y^h ≤ 2^j*x^k)
    (eq : c+(m-1)*n=w*(e*m-1)) (pk : 0 < k)
    (order : c*k ≤ h*((e-1)*n))
    (budget : j*((e-1)*n) ≤ d*(e*m-1)*k + L*(h*((e-1)*n)-c*k)) :
    ¬ x+i ∣ (y+i)^m := by
  intro rev
  have bound : x^(e-1)*y^(m-1) ≤ ((x+i).gcd (y+i))^(e*m-1) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : x ≤ x+i) _)
      (Nat.pow_le_pow_left (by omega : y ≤ y+i) _)).trans
      (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (by omega)))
        (joint_power he hm cap rev))
  refine brake high lower pk order budget ?_
  have py := lt_of_lt_of_le (by positivity : 0 < 2^L) high
  apply (Nat.mul_lt_mul_right (by positivity : 0 < y^((m-1)*n))).mp
  rw [mul_assoc,←pow_add,eq,pow_mul y w,pow_mul x,pow_mul y (m-1),←mul_pow,pow_mul (2:ℕ)]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound n)).trans_lt ?_
  rw [←pow_mul _ (e*m-1),mul_comm (e*m-1),pow_mul _ n,←mul_pow]
  exact Nat.pow_lt_pow_left lim (by omega)

theorem loss_two {x y i w n : ℕ} (hx : 0 < x) (lt : x < y)
    (same : (x+i).primeFactors = (y+i).primeFactors) (miss : ¬ x+i ∣ y+i)
    (le : w ≤ n) (cap : (y+i)^w ∣ (x+i)^n) :
    2^(n-w)*y^w ≤ ((x+i).gcd (y+i))^n :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : y ≤ y+i) _)).trans
    (weighted_loss (by omega) (by omega) same miss le cap
      (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le))

end ErdosWoods.Three.Benelux.Tight
