import Three.BeneluxLastTable

/-! # Excluding negative fifth and sixth remainders -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem back_false {X A s b c d : ℤ} (ap : 129≤A)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) : Table.back A c d = false := by
  have u : (A+8)*c-512-d=b*16 := by linarith only [n]
  have v : (A+8)*b+128-c=s*16 := by linarith only [m]
  unfold Table.back
  dsimp only
  rw [u,Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),
    v,Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),h,
    Int.mul_ediv_cancel _ (by decide : (8:ℤ)≠0),sq,Int.sqrt_eq,Int.natAbs_sq]
  simp [sq,show ¬ A<53 by omega]

theorem fifth_negative {X A s b c d e : ℤ} (ap : 129≤A)
    (dp : 0<d) (od : d%2=1) (res : e%8=d%8) (en : e<0)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) (r : e=(A+8)*d-16*c+2048)
    (eq : (c*d+4096)*(d*e+65536)=(d+128)^4)
    (law : A*(d*e+65536)=(e-4*d-1024)^2) (pe : 0<d*e+65536) : False := by
  let k := -e
  have kp : 0<k := by unfold k;omega
  have diff : k+ d=d-e := by unfold k;ring
  have z : 65536-d*k=d*e+65536 := by unfold k;ring
  have prod : d.toNat*k.toNat ≤ 65535 := by rw [←Int.toNat_mul dp.le kp.le];omega
  have t := Table.fifth (by omega : d.toNat%2=1) (by omega : (k.toNat+d.toNat)%8=0)
    (by omega) prod
  have dv : 65536-d*k ∣ (d+128)^4 := by rw [z,←eq];exact dvd_mul_left _ _
  have nat := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow, show (d+128).natAbs=d.toNat+128 by omega,
    show (65536-d*k).natAbs=65536-d.toNat*k.toNat by
      rw [←Int.toNat_mul dp.le kp.le];have := mul_pos dp kp;omega] at nat
  unfold Table.testFive at t
  rw [Nat.mod_eq_zero_of_dvd nat,Int.toNat_of_nonneg dp.le,Int.toNat_of_nonneg kp.le] at t
  change Table.five d k = true at t
  have u : (A+8)*d+2048+k=c*16 := by unfold k;linarith only [r]
  unfold Table.five at t
  dsimp only at t
  rw [show -k=e by unfold k;omega,z,←law,Int.mul_ediv_cancel _ pe.ne',u,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),back_false ap h m n] at t
  contradiction

theorem sixth_negative {X A s b c d e f : ℤ} (ap : 129≤A)
    (ep : 0<e) (oe : e%2=1) (res : f%8=e%8) (fn : f<0) (le : e<3520)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) (r : e=(A+8)*d-16*c+2048)
    (q : f=(A+8)*e-16*d-8192)
    (eq : (d*e+65536)*(e*f+1048576)=(e-512)^4)
    (law : A*(e*f+1048576)=(f-4*e+4096)^2) (pf : 0<e*f+1048576) : False := by
  let k := -f
  have kp : 0<k := by unfold k;omega
  have diff : k+e=e-f := by unfold k;ring
  have z : 1048576-e*k=e*f+1048576 := by unfold k;ring
  have prod : e.toNat*k.toNat ≤ 1048575 := by rw [←Int.toNat_mul ep.le kp.le];omega
  have t := Table.sixth (by omega : e.toNat%2=1) (by omega : (k.toNat+e.toNat)%8=0)
    (by omega) prod
  have dv : 1048576-e*k ∣ (e-512)^4 := by rw [z,←eq];exact dvd_mul_left _ _
  have nat := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow, show (e-512).natAbs=e.toNat-512+(512-e.toNat) by omega,
    show (1048576-e*k).natAbs=1048576-e.toNat*k.toNat by
      rw [←Int.toNat_mul ep.le kp.le];have := mul_pos ep kp;omega] at nat
  unfold Table.testSix at t
  rw [Nat.mod_eq_zero_of_dvd nat,Int.toNat_of_nonneg ep.le,Int.toNat_of_nonneg kp.le] at t
  change Table.six e k = true at t
  have u : (A+8)*e-8192+k=d*16 := by unfold k;linarith only [q]
  have v : (A+8)*d+2048-e=c*16 := by linarith only [r]
  unfold Table.six at t
  dsimp only at t
  rw [show -k=f by unfold k;omega,z,←law,Int.mul_ediv_cancel _ pf.ne',u,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),v,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),back_false ap h m n] at t
  contradiction

#print axioms fifth_negative
#print axioms sixth_negative
end ErdosWoods.Three.Benelux.Dividing.Nine
