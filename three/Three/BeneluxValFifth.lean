import Three.BeneluxValSaturation

/-! # Two further central orders in the multiplier test -/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ErdosWoods.Three.Benelux.Shared.Val.Frame
variable {x y s U V W : ℕ} (F : Frame x y s U V W)
include F

/-- A second-order congruence at s−2 for the normalized multiplier h. -/
theorem extra_congruence {m L h : ℕ} (eq : (s+1)^3*(s-2)^3*m = T s V * L)
    (k : (s-2)^5 ∣ V*L) (dh : 16*m+30*L=s*h) :
    (s-2)^2 ∣ 108*h+(858*(s-2)-1652)*L := by
  have lo := F.lower
  obtain ⟨q,dq⟩ := k
  have c : (s+1)^3*m = L + (s-2)^2*((5*s^2+s+23)*q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(s-2)^3 from Nat.pow_pos (by omega))
    unfold T at eq
    linarith only [eq,congrArg ((5*s^2+s+23) * ·) dq]
  generalize (5*s^2+s+23)*q = B at c
  have a : (s+1)^3*s*h=16*L+16*(s-2)^2*B+30*(s+1)^3*L := by
    linarith only [c,congrArg ((s+1)^3 * ·) dh]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega:2≤s)
  rw [show 2+r-2=r by omega] at a ⊢
  apply (Nat.dvd_add_iff_left (dvd_mul_right (r^2) ((1890+750*r+90*r^2)*L+48*r*B))).mpr
  refine ⟨(153+113*r+31*r^2+3*r^3)*h+32*B,?_⟩
  linarith only [a,congrArg (r * ·) a,
    congrArg (· * L) (Nat.sub_add_cancel (by omega : 1652≤858*r))]

/-- Allow a multiplier L paying for any deficits at the used primes.
There is no restriction on the size of s or of the smaller start. -/
theorem partial_saturation {L : ℕ} (lp : 0<L) (pay : debt s U V W ∣ L)
    (k : (s-2)^5 ∣ V*L) (small : 1154*L≤s) :
    s^6 < 19000*(x+1)^2*L := by
  have lo := F.lower
  obtain ⟨n,q,_,_⟩ := F.debt_bound
  obtain ⟨r,t⟩ := pay
  let m := n*r
  have eq : (s+1)^3*(s-2)^3*m = T s V * L := by
    unfold m
    rw [←mul_assoc,q,mul_assoc,←t]
  have b := F.small_quotient lp eq
  obtain ⟨h,dh⟩ := F.cubic_congruence eq
  have d := F.extra_congruence eq k dh
  have step := Nat.le_of_dvd (Nat.add_pos_right _ (Nat.mul_pos (by omega) lp)) d
  have z1 : s^3 ≤ 7000*m := by
    have a : (858*(s-2)-1652)*L ≤ 858*s*L := Nat.mul_le_mul_right L (by omega)
    have t1 : 250*s^2 ≤ 1000*108*h := by
      nlinarith only [step,a,Nat.mul_le_mul_left s small,
        Nat.sub_add_cancel (by omega:2≤s),Nat.mul_le_mul_left s lo,lo,
        congrArg (· ^2) (Nat.sub_add_cancel (by omega:2≤s))]
    have ll : 1154^3*L ≤ s^3 := by
      nlinarith only [Nat.pow_le_pow_left small 3,show L≤L^3 from Nat.le_self_pow (by decide) L]
    nlinarith only [Nat.mul_le_mul_left s t1,dh,ll]
  nlinarith only [Nat.mul_le_mul_left (s^3) z1,b,Nat.zero_le ((x+1)^2*L)]

theorem fifth_saturated (e : (s+1)^3 ∣ U*W) (k : (s-2)^5 ∣ V) :
    s^6 < 19000*(x+1)^2 := by
  have z := F.cubic_debt_one e ((pow_dvd_pow (s-2) (by decide:3≤5)).trans k)
  simpa only [mul_one] using F.partial_saturation (by decide : 0<1)
    (by rw [z]) (by simpa only [mul_one] using k) (by simpa only [mul_one] using F.lower)

end ErdosWoods.Three.Benelux.Shared.Val.Frame
