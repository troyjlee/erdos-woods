import Three.BeneluxRegular

/-! # Two alternating Vieta moves on the regular parameter equation -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Regular

theorem move {m n t : ℕ} (hn : 1<n) (ht : 0<t) (cop : m.Coprime n)
    (e : m^2+t=n^2+t*m*n) :
    ∃ r a : ℕ, m=r+t*n ∧ n=a+t*r ∧ 0<r ∧ 0<a ∧
      r.Coprime a ∧ r^2+t=a^2+t*r*a := by
  have mp : 0<m := by
    by_contra! h
    have q := Nat.Coprime.gcd_eq_one cop
    rw [show m=0 by omega,Nat.gcd_zero_left] at q
    omega
  have le : t*n ≤ m := by
    by_contra! h
    have z := Nat.mul_le_mul_right (m*n-1) (show m+1≤t*n by omega)
    have w : 1 ≤ m*n := Nat.mul_pos mp (by omega)
    have a := congrArg (·*(m+1)) (Nat.sub_add_cancel w)
    have b := congrArg (·*(t*n)) (Nat.sub_add_cancel w)
    have c := Nat.mul_le_mul_left m hn
    linarith only [z,a,b,c,Nat.pow_le_pow_left hn 3,congrArg (· * n) e]
  obtain ⟨r,mr⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm] at mr
  rw [mr,Nat.coprime_add_mul_right_left] at cop
  have rp : 0<r := by
    by_contra! z
    have c := cop.gcd_eq_one
    rw [show r=0 by omega,Nat.gcd_zero_left] at c
    omega
  have ep : n^2 = r^2+t*n*r+t := by rw [mr] at e;linarith only [e]
  have nr : t*r<n := Nat.lt_of_mul_lt_mul_left (a:=n) (by nlinarith only [ep,ht,sq_nonneg r])
  obtain ⟨a,na⟩ := Nat.exists_eq_add_of_le nr.le
  rw [add_comm] at na
  rw [na,Nat.coprime_add_mul_right_right] at cop
  refine ⟨r,a,mr,na,rp,by omega,cop,?_⟩
  rw [na] at ep
  linarith only [ep]

theorem terminal {r t : ℕ} (rp : 0<r) (e : r^2+t=1^2+t*r*1) :
    r=1 ∨ r+1=t := by
  by_cases h : r=1
  · exact .inl h
  right
  rcases lt_trichotomy (r+1) t with u|u|u
  · nlinarith only [e,u,show 2≤r by omega,
      Nat.mul_le_mul_left (r-1) (show r+2≤t by omega),
      congrArg (· * (r+2)) (Nat.sub_add_cancel rp),congrArg (· * t) (Nat.sub_add_cancel rp)]
  · exact u
  nlinarith only [e,u,show 2≤r by omega,
    Nat.mul_le_mul_left (r-1) (show t≤r by omega),
    congrArg (· * r) (Nat.sub_add_cancel rp),congrArg (· * t) (Nat.sub_add_cancel rp)]

private theorem interposed {a b : ℕ} (hb : 0<b) (e : a^2=b^2+b+1) : False := by
  rcases le_or_gt a b with h|h
  · nlinarith only [e,Nat.pow_le_pow_left h 2]
  nlinarith only [e,hb,Nat.pow_le_pow_left (show b+1≤a by omega) 2]

theorem long_move {R S t : ℕ} (sn : 1<S) (ht : 0<t) (cop : R.Coprime S)
    (e : (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2)) :
    ∃ r a : ℕ, R^2=r+t*S^2 ∧ S^2=a+t*r ∧ 0<r ∧ 1<a ∧
      r.Coprime a ∧ r^2+t=a^2+t*r*a := by
  obtain ⟨r,a,m,n,rp,ap,c,d⟩ := move (by nlinarith only [sn]) ht (cop.pow 2 2) e
  have hi : 1<a := by
    by_contra! h
    rw [show a=1 by omega] at n d
    rcases terminal rp d with u|u
    · rw [u] at m n
      rw [n] at m
      exact interposed (a:=R) ht (by linarith only [m])
    rw [←u] at n
    exact interposed (a:=S) rp (by linarith only [n])
  exact ⟨r,a,m,n,rp,hi,c,d⟩

theorem seventh {R S t : ℕ} (sn : 1<S) (ht : 0<t) (cop : R.Coprime S)
    (e : (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2)) : t^7 < (R*S)^2 := by
  obtain ⟨r,a,m,n,rp,ap,c,d⟩ := long_move sn ht cop e
  obtain ⟨b,z,u,v,bp,zp,_,_⟩ := move ap ht c d
  have h : t<a := by nlinarith only [v,zp,Nat.mul_le_mul_left t bp]
  have l : t^2<r := by nlinarith only [u,bp,Nat.mul_lt_mul_of_pos_left h ht]
  have q : t^3<S^2 := by nlinarith only [n,ap,Nat.mul_lt_mul_of_pos_left l ht]
  have w : t^4<R^2 := by nlinarith only [m,rp,Nat.mul_lt_mul_of_pos_left q ht]
  rw [mul_pow]
  linarith only [Nat.mul_lt_mul_of_pos_left q (by positivity : 0<t^4),
    Nat.mul_lt_mul_of_pos_right w (by positivity : 0<S^2)]

end ErdosWoods.Three.Benelux.Regular
