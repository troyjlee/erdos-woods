import Three.BeneluxTurnSix
import Three.BeneluxLastSize

/-! # The sixth remainder is positive without a bound on the fifth -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

theorem right_dvd {t A u k q : ℤ} (p : q=4*t^2-u*k)
    (law : A*q=(-k-4*u+8*t)^2) : q ∣ (4*t-k)^4 := by
  refine ⟨A*k^2+8*(4*t-k)^2-16*q,?_⟩
  have s : (4*t-k)^2=(-k-4*u+8*t)*(-k)+4*q := by linarith only [p]
  linarith only [congrArg (fun v => v*k^2) law,
    congrArg (fun v => (v-4*q)^2) s]

theorem probe_at {L u k q : ℕ} {test : ℤ → ℤ → Bool} {flip : Bool}
    (up : 0<u) (kp : 0<k) (eq : L=q+u*k) (hit : probe L test flip u q=true) :
    (if flip then test k u else test u k)=true := by
  have w : q<L := by rw [eq];exact Nat.lt_add_of_pos_right (by positivity)
  unfold probe at hit
  rw [show L-q=u*k by omega,Nat.mul_mod_right,Nat.mul_div_cancel_left _ up] at hit
  simpa [w.not_ge] using hit

theorem sixth_positive {X A s b c d e f : ℤ} (ap : 129≤A)
    (ep : 0<e) (oe : e%2=1) (res : f%8=e%8)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) (r : e=(A+8)*d-16*c+2048)
    (q : f=(A+8)*e-16*d-8192)
    (eq : (d*e+65536)*(e*f+1048576)=(e-512)^4)
    (law : A*(e*f+1048576)=(f-4*e+4096)^2) (pf : 0<e*f+1048576) : 0<f := by
  by_contra! bad
  have fn : f<0 := by omega
  by_cases sm : e<3520
  · exact sixth_negative ap ep oe res fn sm h m n r q eq law pf
  let k := -f
  have kp : 0<k := by unfold k;omega
  have z : 1048576-e*k=e*f+1048576 := by unfold k;ring
  have low : k<298 := by
    by_contra! le
    have a := mul_le_mul (show 3520≤e by omega) le (by decide) ep.le
    omega
  have dv : e*f+1048576 ∣ (4*512-k)^4 :=
    right_dvd (u:=e) (A:=A) (by linarith only [z]) (by unfold k;simpa using law)
  have nat := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_pow,show (4*512-k).natAbs=2048-k.toNat by omega] at nat
  have tab := rows_at (by unfold k;omega : k.toNat%2=1) (by omega) sixth_checked
  have hit := fourth_at (by omega : 0<2048-k.toNat) nat tab
  have t := probe_at (by omega : 0<k.toNat) (by omega : 0<e.toNat)
    (by rw [Nat.mul_comm k.toNat,←Int.toNat_mul ep.le kp.le]
        zify
        rw [abs_of_pos pf,Int.toNat_of_nonneg (mul_pos ep kp).le]
        linarith only [z]) hit
  simp only [ite_true,Int.toNat_of_nonneg ep.le,Int.toNat_of_nonneg kp.le] at t
  have u : (A+8)*e-8192+k=d*16 := by unfold k;linarith only [q]
  have v : (A+8)*d+2048-e=c*16 := by linarith only [r]
  unfold Table.six at t
  dsimp only at t
  rw [show -k=f by unfold k;omega,z,←law,Int.mul_ediv_cancel _ pf.ne',u,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),v,
    Int.mul_ediv_cancel _ (by decide : (16:ℤ)≠0),back_false ap h m n] at t
  contradiction

#print axioms sixth_positive
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
