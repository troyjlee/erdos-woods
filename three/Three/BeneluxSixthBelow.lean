import Three.BeneluxSixthShortTest
import Three.BeneluxSixthBracket

set_option autoImplicit false
set_option maxRecDepth 5000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
open Fifth Turn

private theorem multiple_at {a u h : ℕ} (ap : 129≤a) (r : a%8=1) (al : a<16385)
    (lo : 154000≤u) (hi : u≤173400) (par : 2≤u%4)
    (ha : h∣a^2) (hm : h∣14336*a-u) (big : a≤2*h) : check u a = true := by
  have test := short_checked (i:=(a-129)/8) (by omega)
  unfold mainTest at test
  rw [show 129+8*((a-129)/8)=a by omega] at test
  have f := fourth_at (by omega : 0<a) ha test
  simp only [shortList,big.not_gt,decide_false,Bool.false_or] at f
  let t := 14336*a
  have p : 173400≤t := by unfold t;omega
  have l := Nat.div_le_div_right (show t-173400≤t-u by omega) (c:=h)
  have r := Nat.div_le_div_right (show t-u≤t-154000 by omega) (c:=h)
  have hi' : (t-u)/h < (t-173400)/h+((t-154000)/h+1-(t-173400)/h) := by omega
  have x := block_at (i:=(t-u)/h) l hi' f
  have e : 14336*a - (t-u)/h*h = u := by
    rw [Nat.div_mul_cancel (show h∣t-u from hm)]
    unfold t at *
    omega
  simpa only [e,par.not_gt,decide_false,Bool.false_or] using x

theorem below {A u k h : ℤ} (ap : 129≤A) (res : A%8=1) (al : A<16385)
    (lo : 154000≤u) (hi : u≤173400) (par : 2≤u%4) (hp : 0≤h)
    (ha : h∣A^2) (hm : h∣14336*A-u) (bound : |k|≤h^6)
    (zp : 0≤polynomial A-2*u) (dvd : k∣A^12)
    (eq : (polynomial A-2*u)^2=A^12+16*A^11-8*k) : False := by
  by_cases sm : 2*h<A
  · apply bracket_excludes ap al res zp _ dvd eq
    have t := pow_lt_pow_left₀ sm (by positivity) (by decide : 6≠0)
    linarith only [bound,t,abs_nonneg k]
  have dv {x : ℤ} (px : 0≤x) (d : h∣x^2) : h.toNat∣x.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg hp,Int.toNat_of_nonneg px]
    exact d
  have m : h.toNat∣14336*A.toNat-u.toNat := by
    apply Int.ofNat_dvd.mp
    rw [Int.toNat_of_nonneg hp,Int.natCast_sub (by omega)]
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0≤A),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact hm
  have t := multiple_at (a:=A.toNat) (u:=u.toNat) (h:=h.toNat) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (dv (by omega) ha) m (by omega)
  unfold check at t
  rw [Int.toNat_of_nonneg (by omega : 0≤A),Int.toNat_of_nonneg (by omega : 0≤u)] at t
  have d : A^12+16*A^11-(polynomial A-2*u)^2∣8*A^12 := by
    rw [eq,sub_sub_cancel]
    exact mul_dvd_mul_left _ dvd
  rw [Int.emod_eq_zero_of_dvd d] at t
  simp only [bne_self_eq_false,Bool.false_eq_true] at t

#print axioms below
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
