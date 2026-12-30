import Three.BeneluxTurnSeventh

/-!
# Height from the seventh recurrence step

With f and its successor positive the last square is bounded by
(4f+16384)². Thus f grows at least as the square root of A, and
the earlier steps transfer this lower bound back to X.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

private theorem seventh_bound {A e f g : ℤ} (ap : 129≤A) (fp : 0<f) (fe : f<e) (gp : 0<g)
    (prod : (e*f+1048576)*(f*g+16777216)=(f+2048)^4)
    (law : A*(f*g+16777216)=(g-4*f-16384)^2) :
    1024^2*A < (f+4096)^2 := by
  have h : g<8*f+32768 := by
    by_contra! bad
    have l : f^2+1048576≤e*f+1048576 := by linarith only [mul_lt_mul_of_pos_right fe fp]
    have r := mul_le_mul_of_nonneg_left bad fp.le
    have a := mul_le_mul l (add_le_add_left r 16777216) (by positivity) (by linarith only [l,sq_nonneg f])
    linarith only [a,prod,pow_pos fp 3,pow_pos fp 4]
  have m : (g-4*f-16384)^2 ≤ (4*f+16384)^2 := by
    nlinarith only [mul_nonneg gp.le (sub_nonneg.mpr h.le)]
  linarith only [law,m,mul_pos (by omega : 0<A) (mul_pos fp gp)]

private theorem final_steps {X A s b c d : ℤ} (ap : 129≤A) (res : A%8=1)
    (dp : 0<d) (dc : d<c) (od : d%2=1)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) (law : A*(c*d+4096)=(d-4*c+256)^2) :
    ∃ f : ℤ, 1024^2*A < (f+4096)^2 ∧ A^2*(f-8)<256*d ∧ 7500<f := by
  let e := (A+8)*d-16*c+2048
  have eq : (c*d+4096)*(d*e+65536)=(d+128)^4 := by
    unfold e
    linarith only [congrArg (fun u : ℤ => d^2*u) law]
  have y : A*(d*e+65536)=(e-4*d-1024)^2 := by
    unfold e;linarith only [law]
  have u (z : ℤ) : (A+8)*z%8=z%8 := by
    rw [Int.mul_emod,show (A+8)%8=1 by omega,one_mul,Int.emod_emod]
  have re : e%8=d%8 := by unfold e;have := u d;omega
  have oe : e%2=1 := by omega
  have pe : 0<d*e+65536 := by
    have cp : 0<c := by omega
    apply pos_of_mul_pos_right _ (by positivity : 0≤c*d+4096)
    rw [eq];positivity
  have ep : 0<e := by
    by_contra! en
    exact fifth_negative ap dp od re (by omega) h m n rfl eq y pe
  obtain ⟨cost,ed⟩ := fifth_cost ap dp dc ep eq y
  let f := (A+8)*e-16*d-8192
  have prod : (d*e+65536)*(e*f+1048576)=(e-512)^4 := by
    unfold f
    linarith only [congrArg (fun u : ℤ => e^2*u) y]
  have z : A*(e*f+1048576)=(f-4*e+4096)^2 := by
    unfold f;linarith only [y]
  have rf : f%8=e%8 := by unfold f;have := u e;omega
  have pf : 0<e*f+1048576 := by
    apply pos_of_mul_pos_right _ pe.le
    rw [prod]
    exact (pow_pos (sq_pos_of_ne_zero (by omega : e-512≠0)) 2 : 0<((e-512)^2)^2) |>.trans_eq
      (by ring)
  have fp := Turn.sixth_positive ap ep oe rf h m n rfl rfl prod z pf
  have high : 1024<e := by
    by_contra! sm
    have a : (e-512)^2≤512^2 := by nlinarith only [ep,sm]
    have b : (e-512)^4≤512^4 := by
      simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) a 2
    linarith only [prod,b,mul_pos dp ep,mul_pos ep fp,mul_pos (mul_pos dp ep) (mul_pos ep fp)]
  have fe : f<e := descent (t:=512) high (by decide) ed prod
  have af : A*f<16*e := by
    apply lt_of_mul_lt_mul_right _ ep.le
    have m : (f-4*e+4096)^2≤(4*e)^2 := by
      nlinarith only [mul_nonneg (show 0≤f+4096 by omega) (show 0≤8*e-f-4096 by omega)]
    linarith only [z,ap,m]
  let g := (A+8)*f-16*e+32768
  have pr : (e*f+1048576)*(f*g+16777216)=(f+2048)^4 := by
    unfold g;linarith only [congrArg (fun u : ℤ => f^2*u) z]
  have law₇ : A*(f*g+16777216)=(g-4*f-16384)^2 := by
    unfold g;linarith only [z]
  have pg : 0<f*g+16777216 := by
    apply pos_of_mul_pos_right _ pf.le
    rw [pr];positivity
  have rg : g%8=f%8 := by unfold g;have := u f;omega
  have gp := seventh_positive ap fp (by omega) (by omega) h m n rfl rfl rfl pr law₇ pg
  have lb := seventh_bound ap fp fe gp pr law₇
  refine ⟨f,lb,?_,?_⟩
  · have aa : 0<A := by omega
    linarith only [cost,mul_lt_mul_of_pos_left af aa,
      pow_le_pow_left₀ (by decide : (0:ℤ)≤129) ap 2]
  by_contra! bad
  nlinarith only [ap,lb,pow_le_pow_left₀ (by omega : 0≤f+4096)
    (show f+4096≤11596 by omega) 2]

theorem deep_height {X A s : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 129≤A)
    (res : A%8=1) (par : s%2=1) (sm : s≤2*X^2+2)
    (eq : A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2) :
    ∃ f : ℤ, 7500<f ∧ 1024^2*A < (f+4096)^2 ∧ A^6*(f-8)<8388608*X^2 := by
  obtain ⟨b,c,d,bp,big,cb,dp,od,h,m,n,eq₄,third,bound,ac,_⟩ :=
    odd_chain high lo ap (by omega) par sm eq
  have dc : d<c := descent (t:=32) big (by decide) cb eq₄
  obtain ⟨f,est,lower,highf⟩ := final_steps ap res dp dc od h m n third
  have ad : A*d<16*c := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0≤c)
    have z : (d-4*c+256)^2≤(4*c)^2 := by
      nlinarith only [mul_nonneg (show 0≤d+256 by omega) (show 0≤8*c-d-256 by omega)]
    linarith only [third,ap,z]
  have aa : 0<A := by omega
  refine ⟨f,highf,est,?_⟩
  linarith only [bound,mul_lt_mul_of_pos_left ac (show 0<A^2 by positivity),
    mul_lt_mul_of_pos_left ad (show 0<A^3 by positivity),
    mul_le_mul_of_nonneg_left lower.le (show 0≤A^4 by positivity)]

#print axioms deep_height
end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
