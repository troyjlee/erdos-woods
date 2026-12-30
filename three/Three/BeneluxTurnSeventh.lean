import Three.BeneluxTurnPositive
import Three.BeneluxTurnFirst
import Three.BeneluxTurnOther

/-! # Positive seventh remainder on the odd branch -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

private theorem test_seven {e f k : ℤ} (fp : 0<f) (kp : 0<k) (of' : f%2=1) (ok : k%2=1)
    (prod : (e*f+1048576)*(16777216-f*k)=(f+2048)^4)
    {A : ℤ} (law : A*(16777216-f*k)=(-k-4*f-16384)^2)
    (pos : 0<16777216-f*k) : seven f k = true := by
  let a := (16777216-f*k).toNat
  have eq : 16777216=a+f.toNat*k.toNat := by
    unfold a;rw [←Int.toNat_mul fp.le kp.le];have := mul_pos fp kp;omega
  by_cases sm : f<4096
  · have dv : 16777216-f*k∣(f+2048)^4 := by rw [←prod];exact dvd_mul_left _ _
    have d := Int.natAbs_dvd_natAbs.mpr dv
    rw [Int.natAbs_pow,show (f+2048).natAbs=f.toNat+2048 by omega,
      show (16777216-f*k).natAbs=a by unfold a;omega] at d
    have h := fourth_at (p:=probe 16777216 seven false f.toNat) (by omega : 0<f.toNat+2048) d
      (rows_at (p:=seventh) (by omega : f.toNat%2=1) (by omega) seventh_checked)
    have t := probe_at (by omega) (by omega) eq h
    simpa only [Bool.false_eq_true,ite_false,Int.toNat_of_nonneg fp.le,Int.toNat_of_nonneg kp.le] using t
  have sk : k<4096 := by
    by_contra! bad
    have := mul_le_mul (show 4096≤f by omega) bad (by decide) fp.le
    omega
  have dv := right_dvd (u:=f) (t:=-2048) (k:=k) (A:=A) (q:=16777216-f*k)
    (by ring) (by linarith only [law])
  have d := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow,show (4*(-2048)-k).natAbs=k.toNat+8192 by omega,
    show (16777216-f*k).natAbs=a by unfold a;omega] at d
  have h := fourth_at (p:=probe 16777216 seven true k.toNat) (by omega : 0<k.toNat+8192) d
    (rows_at (p:=dual) (by omega : k.toNat%2=1) (by omega) dual_checked)
  rw [Nat.mul_comm f.toNat] at eq
  have t := probe_at (by omega) (by omega) eq h
  simpa only [ite_true,Int.toNat_of_nonneg fp.le,Int.toNat_of_nonneg kp.le] using t

theorem seventh_positive {X A s b c d e f g : ℤ} (ap : 129≤A)
    (fp : 0<f) (of' : f%2=1) (og : g%2=1)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) (r : e=(A+8)*d-16*c+2048)
    (q : f=(A+8)*e-16*d-8192) (w : g=(A+8)*f-16*e+32768)
    (prod : (e*f+1048576)*(f*g+16777216)=(f+2048)^4)
    (law : A*(f*g+16777216)=(g-4*f-16384)^2) (pg : 0<f*g+16777216) : 0<g := by
  by_contra! bad
  let k := -g
  have kp : 0<k := by unfold k;omega
  have z : 16777216-f*k=f*g+16777216 := by unfold k;ring
  have t := test_seven (e:=e) (A:=A) fp kp of' (by unfold k;omega)
    (by rw [z];exact prod) (by rw [z];unfold k;simpa using law) (by omega)
  have a : (A+8)*f+32768+k=e*16 := by unfold k;linarith only [w]
  have u : (A+8)*e-8192-f=d*16 := by linarith only [q]
  have v : (A+8)*d+2048-e=c*16 := by linarith only [r]
  unfold seven at t
  dsimp only at t
  rw [show -k=g by unfold k;omega,z,←law,Int.mul_ediv_cancel _ pg.ne',a,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),u,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),v,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),back_false ap h m n] at t
  contradiction

#print axioms seventh_positive
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
