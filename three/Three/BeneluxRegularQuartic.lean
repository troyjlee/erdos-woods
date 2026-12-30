import Three.BeneluxRegularMove

/-! # The next two square obstructions and the regular branch height -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Regular

private theorem gap {n h : ℕ} (l : h^2<4*n^2) (u : 4*n^2<(h+1)^2) : False := by
  rcases le_or_gt (2*n) h with a|a
  · nlinarith only [l,Nat.pow_le_pow_left a 2]
  nlinarith only [u,Nat.pow_le_pow_left (show h+1 ≤ 2*n by omega) 2]

private theorem quartic_pos {n t : ℕ} (ht : 0<t)
    (e : n^2=t^4+t^3+3*t^2+2*t+1) : False := by
  apply gap (n:=n) (h:=2*t^2+t+2)
  · nlinarith only [e,ht,sq_nonneg t]
  nlinarith only [e,sq_nonneg (t-1:ℤ)]

private theorem quartic_neg {n t : ℕ} (ht : 0<t)
    (e : n^2=t^4+3*t^3+6*t^2+5*t+2) : False := by
  apply gap (n:=n) (h:=2*t^2+3*t+3)
  · nlinarith only [e,ht,sq_nonneg t]
  nlinarith only [e,ht,sq_nonneg t]

theorem eleventh {R S t : ℕ} (sn : 1<S) (ht : 0<t) (cop : R.Coprime S)
    (e : (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2)) :
    t^4*(t+1)<S^2 ∧ t^6<R^2 ∧ t^11<(R*S)^2 := by
  obtain ⟨r,a,m,n,rp,ap,c,d⟩ := long_move sn ht cop e
  obtain ⟨b,z,u,v,bp,zp,bc,bd⟩ := move ap ht c d
  have zh : 1<z := by
    by_contra! h
    rw [show z=1 by omega] at bd v
    rcases terminal bp bd with l|l
    · rw [l] at u v
      rw [n,u,v] at m
      exact quartic_pos (n:=R) ht (by linarith only [m])
    rw [u,v,←l] at n
    exact quartic_neg (n:=S) bp (by linarith only [n])
  obtain ⟨i,j,f,g,ip,jp,_,_⟩ := move zh ht bc bd
  have h : t<z := by nlinarith only [g,jp,Nat.mul_le_mul_left t ip]
  have l : t^2<b := by nlinarith only [f,ip,Nat.mul_lt_mul_of_pos_left h ht]
  have p : t^3<a := by nlinarith only [v,zp,Nat.mul_lt_mul_of_pos_left l ht]
  have y : t^4<r := by nlinarith only [u,bp,Nat.mul_lt_mul_of_pos_left p ht]
  have q : t^5<S^2 := by nlinarith only [n,ap,Nat.mul_lt_mul_of_pos_left y ht]
  have w : t^6<R^2 := by nlinarith only [m,rp,Nat.mul_lt_mul_of_pos_left q ht]
  have j1 : t*(t+1)<b := by nlinarith only [f,ip,Nat.mul_le_mul_left t (show t+1≤z by omega)]
  have j2 : t^2*(t+1)<a := by nlinarith only [v,zp,Nat.mul_lt_mul_of_pos_left j1 ht]
  have j3 : t^3*(t+1)<r := by nlinarith only [u,bp,Nat.mul_lt_mul_of_pos_left j2 ht]
  have j4 : t^4*(t+1)<S^2 := by nlinarith only [n,ap,Nat.mul_lt_mul_of_pos_left j3 ht]
  refine ⟨j4,w,?_⟩
  rw [mul_pow]
  linarith only [Nat.mul_lt_mul_of_pos_left q (by positivity : 0<t^6),
    Nat.mul_lt_mul_of_pos_right w (by positivity : 0<S^2)]

end ErdosWoods.Three.Benelux.Regular
