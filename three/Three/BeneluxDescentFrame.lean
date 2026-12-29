import Three.BeneluxDescentCentre

/-!
# The two exterior choices of centre

For the upper choice write H for the odd gcd at a+2 and b+2,
t=(a+2)/H, E=D/H. For the lower choice use a-1 and b-1.
The compressed first coordinate W is t times the product of the two
low quotients in either case.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

def upperG (a b : ℕ) := oddGcd (a+2) (b+2)
def lowerG (a b : ℕ) := oddGcd (a-1) (b-1)
def part (a b : ℕ) := a / oddGcd a b
def upperLow (a b : ℕ) := part (a+2) (b+2)
def lowerLow (a b : ℕ) := part (a-1) (b-1)

theorem part_mul (x y : ℕ) : oddGcd x y * part x y = x :=
  Nat.mul_div_cancel' (oddGcd_dvd _ _).1

private theorem cop {N M : ℕ} (dvd : M ∣ N+2) (odd : M.Coprime 2) : M.Coprime N := by
  have d := (Nat.dvd_add_iff_right (Nat.gcd_dvd_right M N)).mpr
    ((Nat.gcd_dvd_left M N).trans dvd)
  exact (odd.of_dvd_left (Nat.gcd_dvd_left M N)).eq_one_of_dvd d

private theorem cop' {N M : ℕ} (dvd : M ∣ N) (odd : M.Coprime 2) : M.Coprime (N+2) := by
  have d := (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left M (N+2)).trans dvd)).mpr
    (Nat.gcd_dvd_right M (N+2))
  exact (odd.of_dvd_left (Nat.gcd_dvd_left M (N+2))).eq_one_of_dvd d

theorem upper_coprime (a b : ℕ) : (upperG a b).Coprime (b*(b+1)) := by
  have d := (oddGcd_dvd (a+2) (b+2)).2
  exact (cop d (oddGcd_coprime (by omega))).mul_right
    (Nat.Coprime.of_dvd_left d (show (b+2).Coprime (b+1) from Nat.coprime_self_add_left.mpr
      (Nat.coprime_one_left _)))

theorem lower_coprime {a b : ℕ} (ha : 1 < a) (lt : a < b) :
    (lowerG a b).Coprime (b*(b+1)) := by
  have d := (oddGcd_dvd (a-1) (b-1)).2
  have c : (b-1).Coprime b := by
    have : (b-1).Coprime (b-1+1) := by simp
    rwa [Nat.sub_add_cancel (by omega : 1≤b)] at this
  apply (Nat.Coprime.of_dvd_left d c).mul_right
  have cp := cop' d (oddGcd_coprime (by omega))
  rwa [show b-1+2=b+1 by omega] at cp

private theorem extract {a b M : ℕ} (d : M ∣ b-a) (c : M.Coprime (b*(b+1))) :
    M * (gap a b / M) = gap a b := by
  apply Nat.mul_div_cancel'
  apply (c.of_dvd_right (mul_dvd_mul (Nat.gcd_dvd_right a b)
    (Nat.gcd_dvd_right (a+1) (b+1)))).dvd_of_dvd_mul_left
  rwa [gap_mul]

theorem upper_factor (a b : ℕ) : upperG a b * (gap a b / upperG a b) = gap a b := by
  have h := oddGcd_dvd (a+2) (b+2)
  exact extract (by simpa [upperG] using Nat.dvd_sub h.2 h.1) (upper_coprime _ _)

theorem lower_factor {a b : ℕ} (ha : 1 < a) (lt : a < b) :
    lowerG a b * (gap a b / lowerG a b) = gap a b := by
  have h := oddGcd_dvd (a-1) (b-1)
  exact extract (by rw [show b-a=b-1-(a-1) by omega]; exact Nat.dvd_sub h.2 h.1)
    (lower_coprime ha lt)

private theorem main (a b z H t : ℕ) (hz : H*t=z) :
    a.gcd b * (a+1).gcd (b+1) * H * (base a b*t) = a*(a+1)*z := by
  unfold base
  rw [mul_mul_mul_comm _ H _ t, hz, mul_mul_mul_comm,low_mul,low_mul]

theorem upper_centre {a b : ℕ} (lt : a < b) :
    Centre (a+1) (b+1) (a.gcd b * upperG a b) (base a b * upperLow a b)
      (gap a b / upperG a b) := by
  constructor
  · exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right a b) (show b.Coprime (b+1) by simp)).mul_left
      ((upper_coprime _ _).of_dvd_right (dvd_mul_left _ _))
  · rw [←mul_assoc _ _ (upperG a b),mul_comm ((a+1).gcd (b+1)) (a.gcd b),
      main a b (a+2) (upperG a b) (upperLow a b) (part_mul _ _)]
    ring
  · rw [mul_left_comm,←mul_assoc, mul_assoc _ (upperG a b), upper_factor, gap_mul]
    omega

theorem lower_centre {a b : ℕ} (ha : 1 < a) (lt : a < b) :
    Centre a b ((a+1).gcd (b+1) * lowerG a b) (base a b * lowerLow a b)
      (gap a b / lowerG a b) := by
  constructor
  · exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right (a+1) (b+1))
      (show (b+1).Coprime b by simp)).mul_left
      ((lower_coprime ha lt).of_dvd_right (dvd_mul_right _ _))
  · rw [←mul_assoc _ _ (lowerG a b), main a b (a-1) (lowerG a b) (lowerLow a b) (part_mul _ _)]
    have e := Nat.sub_add_cancel (by omega : 1≤a)
    nlinarith [congrArg (fun t => a*(a+1)*t) e]
  · rw [←mul_assoc,mul_assoc _ (lowerG a b),lower_factor ha lt,gap_mul]
    omega

#print axioms upper_centre
#print axioms lower_centre
end ErdosWoods.Three.Benelux.Descent
