import Three.BeneluxDescentParity

/-!
# A parity obstruction for the negative Pell equation of discriminant m²+1

For X²+1=(m²+1)Y² with X positive, X cannot be divisible by 2m.
For a nonminimal solution put t=X−mY. Then Y(Y−2mt)=t²+1.
The positive solution (t−m(Y−2mt),Y−2mt) is smaller, and its
first coordinate differs from X by a multiple of 2m.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent

theorem pell_excludes_double {m X Y : ℕ} (hm : 0 < m) (hx : 0 < X)
    (eq : X^2 + 1 = (m^2 + 1)*Y^2) : ¬2*m ∣ X := by
  induction X using Nat.strong_induction_on generalizing Y with
  | h X ih =>
    intro d
    have mx := Nat.le_of_dvd hx d
    have y : 1 < Y := by
      by_contra! lt
      have u := Nat.pow_le_pow_left lt 2
      have v := Nat.mul_le_mul_left (m^2+1) u
      nlinarith only [eq,v,Nat.pow_lt_pow_left (show m<X by omega) (by decide : 2≠0)]
    have h : m*Y < X := by
      by_contra! lt
      nlinarith only [eq,Nat.pow_le_pow_left lt 2,Nat.pow_lt_pow_left y (by decide : 2≠0)]
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h.le
    have pt : 0<t := by omega
    have diff : Y*(2*m*t)+t^2+1=Y^2 := by rw [ht] at eq; nlinarith only [eq]
    have hy : 2*m*t < Y := by
      apply Nat.lt_of_mul_lt_mul_left (a:=Y)
      rw [←sq]
      omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hy.le
    have pu : 0<u := by omega
    have tu : Y*u=t^2+1 := by rw [hu] at diff ⊢; nlinarith only [diff]
    have hu' : m*u < t := by
      apply Nat.lt_of_mul_lt_mul_left (a:=Y)
      calc
        Y*(m*u) = m*(t^2+1) := by rw [←tu]; ring
        _ ≤ m*(2*t^2) := Nat.mul_le_mul_left _ (by have : 0 < t^2 := (by positivity); omega)
        _ = 2*m*t*t := by ring
        _ < Y*t := Nat.mul_lt_mul_of_pos_right hy pt
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu'.le
    have pv : 0<v := by omega
    have lt : v < X := by have : 0<m*Y := (by positivity); omega
    have pell : v^2+1 = (m^2+1)*u^2 := by
      rw [hu,hv] at tu
      nlinarith only [tu]
    apply ih v lt pv pell
    have id : X = 2*m*(m*t+u)+v := by
      calc X = m*(2*m*t+u)+(m*u+v) := by rw [ht,hu,hv]
           _ = _ := by ring
    rw [id] at d
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr d

#print axioms pell_excludes_double
end ErdosWoods.Three.Benelux.Descent
