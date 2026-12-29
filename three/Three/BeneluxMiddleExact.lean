import Three.BeneluxFirstExact

/-!
# The middle column at an exact reduced gap

If the common reduced gap is one and the middle gcd is fully
used, the large centre must be either a square or a cube of the
small one. Either case contradicts multiplicative independence.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
open Reduced

theorem Reduced.unused_pos {a b : ℕ} (ha : 0 < a) : 0 < unused a b :=
  Nat.pos_of_dvd_of_pos (unused_dvd a b) (Nat.gcd_pos_of_pos_left b ha)

theorem Reduced.unused_one {a b : ℕ} (ha : 0 < a)
    (same : a.primeFactors = b.primeFactors) (one : unused a b = 1) :
    a.gcd b = a ∧ a^2 ∣ b := by
  have e : low a b = 1 := by
    by_contra bad
    obtain ⟨p,pr,hit⟩ := Nat.exists_prime_and_dvd bad
    have mem := Nat.mem_primeFactors.mpr ⟨pr,hit,(low_pos ha).ne'⟩
    have d : p ∣ rad (low a b) := Finset.dvd_prod_of_mem _ mem
    exact pr.not_dvd_one (one ▸ d.trans (drop_rad ha same))
  have id := low_mul a b
  rw [e,mul_one] at id
  have g := square_unused a b
  rw [one,mul_one,id] at g
  exact ⟨id,Nat.gcd_eq_left_iff_dvd.mp g⟩

namespace Shared

/-- A divisor of X²-1 of the form zX-1 is either X-1 or X²-1. -/
theorem divisor_shape {X z T : ℕ} (hx : 1 < X) (hz : 0 < z)
    (eq : T * (z*X-1) + 1 = X^2) :
    z = 1 ∨ z = X := by
  have lb : X ≤ z*X := Nat.le_mul_of_pos_left _ hz
  have step : 0 < z*X-1 := by omega
  have tp : 0 < T := by
    by_contra! h
    rw [show T=0 by omega,zero_mul,zero_add] at eq
    nlinarith
  have small : T ≤ X+1 := by
    apply Nat.le_of_mul_le_mul_right (c:=X-1) _ (by omega)
    calc
      _ ≤ T*(z*X-1) := Nat.mul_le_mul_left _ (by omega)
      _ = (X+1)*(X-1) := by
        have u : (X+1)*(X-1)+1=X^2 := by
          rw [←Nat.sq_sub_sq,one_pow];nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ X^2)]
        omega
  have eq' : T*z*X = X^2 + (T-1) := by
    have f := congrArg (T * ·) (Nat.sub_add_cancel (show 1 ≤ z*X by omega))
    rw [mul_add,mul_one,←mul_assoc T z X] at f
    omega
  have add : X ∣ X^2+(T-1) := by rw [←eq'];exact dvd_mul_left _ _
  have d := (Nat.dvd_add_iff_right (dvd_pow_self X (by decide : 2 ≠ 0))).mpr add
  by_cases t : T=1
  · right
    rw [t,one_mul,Nat.sub_self,add_zero,pow_two] at eq'
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0<X) eq'
  left
  have mx := Nat.le_of_dvd (show 0 < T-1 by omega) d
  have e : z*X=X := by
    apply Nat.eq_of_mul_eq_mul_left tp
    rw [←mul_assoc,eq',show T=X+1 by omega,Nat.add_sub_cancel]
    ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<X) (e.trans (one_mul _).symm)

/-- In a matching triple an exact determinant leaves some of the
middle gcd unused, even without any bounds on the exponents. -/
theorem exact_middle {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (tight : commonGap x y = 1) : 1 < unused (x+1) (y+1) := by
  have pos : 0 < unused (x+1) (y+1) := unused_pos (by omega)
  by_contra! small
  obtain ⟨mid,dv⟩ := unused_one (by omega : 0 < x+1) (same 1 (by decide)) (by omega)
  obtain ⟨z,eq⟩ := dv
  have zp : 0 < z := Nat.pos_of_mul_pos_left (by rw [←eq];omega :
    0 < (x+1)^2*z)
  let H := (x.gcd y).gcd ((x+2).gcd (y+2))
  have det : x.gcd y * (x+2).gcd (y+2) = H * (z*(x+1)-1) := by
    have d := determinant_identity x y
    have diff : y-x = (z*(x+1)-1)*(x+1) := by
      rw [Nat.sub_mul,one_mul,show z*(x+1)*(x+1) = (x+1)^2*z by ring,←eq]
      omega
    rw [tight,mul_one,mid,mul_right_comm,diff,←mul_assoc H] at d
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos x) d
  have shape : (H*low x y*low (x+2) (y+2)) * (z*(x+1)-1)+1=(x+1)^2 := by
    rw [show H*low x y*low (x+2) (y+2)*(z*(x+1)-1) =
        H*(z*(x+1)-1)*(low x y*low (x+2) (y+2)) by ring,
      ←det,mul_mul_mul_comm,low_mul,low_mul]
    ring
  rcases divisor_shape (by omega) zp shape with h|h
  · exact centre_ne (m:=2) (n:=1) hx lt same (by decide) (by rw [pow_one,eq,h,mul_one])
  exact centre_ne (m:=3) (n:=1) hx lt same (by decide) (by rw [pow_one,eq,h];ring)

#print axioms divisor_shape
#print axioms exact_middle

end Shared
end ErdosWoods.Three.Benelux
