import Three.BeneluxLastNegative
import Three.BeneluxFourthDescent

/-!
# A lower bound on the fourth remainder

For positive consecutive remainders c,d with d<c, a small d would
give a fifth remainder below 3520. After the two finite sign checks,
the sixth product identity and its square force a larger value.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem descent {a b c t : ℤ} (bp : 2*t<b) (tp : 0<t)
    (ab : b<a)
    (eq : (a*b+(t^2)/4)*(b*c+4*t^2)=(b-t)^4) : c<b := by
  by_contra! bad
  have h : 0<b := by omega
  have sq : 0≤t^2/4 := by have := sq_nonneg t;omega
  have l : b^2≤a*b+t^2/4 := by linarith only [sq,mul_lt_mul_of_pos_right ab h]
  have r : b^2≤b*c+4*t^2 := by linarith only [sq_nonneg t,mul_le_mul_of_nonneg_left bad h.le]
  have u := pow_lt_pow_left₀ (by omega : b-t<b) (by omega : 0≤b-t) (by decide : 4≠0)
  linarith only [eq,u,mul_le_mul l r (sq_nonneg _) ((sq_nonneg _).trans l)]

private theorem fifth_size {A c d e : ℤ} (ap : 129≤A)
    (dp : 0<d) (dc : d<c) (small : d<210*A) (ep : 0<e)
    (eq : (c*d+4096)*(d*e+65536)=(d+128)^4)
    (law : A*(d*e+65536)=(e-4*d-1024)^2) : e<3520 ∧ e<d := by
  have x : e<8*d+2048 := by
    by_contra! bad
    have l : d^2+4096≤c*d+4096 := by linarith only [mul_lt_mul_of_pos_right dc dp]
    have r := mul_le_mul_of_nonneg_left bad dp.le
    have a := mul_le_mul l (add_le_add_left r 65536) (by positivity) (by linarith only [l,sq_nonneg d])
    linarith only [a,eq,pow_pos dp 3,pow_pos dp 4]
  have z : A*(d*e+65536)≤(4*d+1024)^2 := by
    rw [law]
    nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr x.le)]
  have y : A*e<16*d+8192 := by
    apply lt_of_mul_lt_mul_right _ dp.le
    linarith only [ap,z]
  constructor
  · by_contra! bad
    linarith only [small,ap,y,mul_le_mul_of_nonneg_left bad (show 0≤A by omega)]
  by_contra! bad
  have u : 129*(d*d+65536)≤A*(d*e+65536) :=
    mul_le_mul ap (by linarith only [mul_le_mul_of_nonneg_left bad dp.le])
      (by positivity) (by omega)
  linarith only [u,z,sq_nonneg (d-37),sq_nonneg (d-36)]

private theorem sixth_positive {A d e f : ℤ} (ap : 129≤A)
    (ep : 0<e) (ed : e<d) (le : e<3520) (fp : 0<f)
    (eq : (d*e+65536)*(e*f+1048576)=(e-512)^4)
    (law : A*(e*f+1048576)=(f-4*e+4096)^2) : False := by
  have dp : 0<d := by omega
  have high : 1024<e := by
    by_contra! sm
    have a : (e-512)^2≤512^2 := by nlinarith only [ep,sm]
    have b : (e-512)^4≤512^4 := by
      simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) a 2
    linarith only [eq,b,mul_pos dp ep,mul_pos ep fp,mul_pos (mul_pos dp ep) (mul_pos ep fp)]
  have fe : f<e := descent (t:=512) high (by decide) ed eq
  have z : 129*1048576 ≤ (f-4*e+4096)^2 := by
    rw [←law]
    exact mul_le_mul ap (by linarith only [mul_pos ep fp]) (by decide) (by omega)
  have u : (f-4*e+4096)^2 ≤ 9984^2 := by
    nlinarith only [mul_nonneg (show 0≤9984+(f-4*e+4096) by omega)
      (show 0≤9984-(f-4*e+4096) by omega)]
  linarith only [z,u]

private theorem fourth_lower {X A s b c d : ℤ} (ap : 129≤A) (res : A%8=1)
    (dp : 0<d) (dc : d<c) (od : d%2=1)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (n : d=(A+8)*c-16*b-512) (law : A*(c*d+4096)=(d-4*c+256)^2) :
    210*A≤d := by
  by_contra! small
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
  obtain ⟨le,ed⟩ := fifth_size ap dp dc small ep eq y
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
  by_cases fn : f<0
  · exact sixth_negative ap ep oe rf fn le h m n rfl rfl prod z pf
  exact sixth_positive ap ep ed le (by omega) prod z

theorem fourth_height {X A s : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 129≤A)
    (res : A%8=1) (par : s%2=1) (sm : s≤2*X^2+2)
    (eq : A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2) :
    210*A^5<32768*X^2 := by
  obtain ⟨b,c,d,bp,big,cb,dp,od,h,m,n,eq₄,third,bound,ac,_⟩ :=
    odd_chain high lo ap (by omega) par sm eq
  have dc : d<c := descent (t:=32) big (by decide) cb eq₄
  have lower := fourth_lower ap res dp dc od h m n third
  have ad : A*d<16*c := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0≤c)
    have z : (d-4*c+256)^2≤(4*c)^2 := by
      nlinarith only [mul_nonneg (show 0≤d+256 by omega) (show 0≤8*c-d-256 by omega)]
    linarith only [third,ap,z]
  have aa : 0<A := by omega
  linarith only [bound,mul_lt_mul_of_pos_left ac (show 0<A^2 by positivity),
    mul_lt_mul_of_pos_left ad (show 0<A^3 by positivity),
    mul_le_mul_of_nonneg_left lower (show 0≤A^4 by positivity)]

#print axioms fourth_height
end ErdosWoods.Three.Benelux.Dividing.Nine
