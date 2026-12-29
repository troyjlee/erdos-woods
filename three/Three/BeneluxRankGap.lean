import Three.BeneluxRankOdd

/-!
# A multiplicity gap in the center

Suppose N = T² D, T divides the center X and T is a multiple of 3.
The two endpoint factors A and B forced by a dependence then lie
in the progression 1 mod T, and 3(AB−1) = 2T²D. Hence T² divides
3(A+B−2). The resulting bound forces D to exceed T/3.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem progressions {A B T D : ℕ} (ap : 1<A) (bp : 1<B) (tp : 0<T)
    (eq : 3*(A*B)=2*T^2*D+3) (a : T ∣ A-1) (b : T ∣ B-1) :
    T ≤ 2*D+2 := by
  let u := A-1
  let v := B-1
  have up : 0<u := by unfold u;omega
  have vp : 0<v := by unfold v;omega
  have ut : T≤u := Nat.le_of_dvd up a
  have vt : T≤v := Nat.le_of_dvd vp b
  have eu : A=u+1 := by unfold u;omega
  have ev : B=v+1 := by unfold v;omega
  have mul : 3*(u+v) + 3*(u*v) = 2*T^2*D := by
    rw [eu,ev] at eq
    linarith only [eq]
  have f : T^2 ∣ 3*(u*v) := by
    rw [pow_two]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul a b) _
  have t : T^2 ∣ 3*(u+v) := (Nat.dvd_add_iff_left f).mpr (by
    rw [mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have gt := Nat.le_of_dvd (by positivity : 0 < 3*(u+v)) t
  have cu : T*(u+v) ≤ u*v + T^2 := by nlinarith only [ut,vt]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<T^2)
  linarith only [mul,gt,cu,Nat.mul_le_mul_left T gt]

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem gap_test {T D : ℕ} (tp : 0<T) (dt : 3 ∣ T) (dx : T ∣ x+1)
    (eq : N=T^2*D) (sm : 3*D ≤ T)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  have d3 := dt.trans dx
  obtain ⟨t,ht⟩ := dt
  let H := t*T*D
  have nh : N=3*H := by unfold H; rw [eq,ht];ring
  have dh : 3 ∣ H := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 3 ∣ T from ⟨t,ht⟩) _) _
  have td : T ∣ H := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have td' := Nat.dvd_gcd dx (dvd_mul_of_dvd_right td 2)
  rcases F.outer_alternative d3 h with ok|⟨z,m,n,zp,mp,np,pw⟩
  · exact ok
  have red : away (2*N+3) = 2*H+1 := by
    rw [show 2*N+3=3*(2*H+1) by omega,away_mul,away_eq (show ¬3 ∣ 2*H+1 by omega)]
    have t : away 3=1 := by rw [away,Nat.prime_three.factorization_self];decide
    rw [t,one_mul]
  rw [red] at pw
  obtain ⟨A,B,ap,bp,ab,_,_,_,ra,rb⟩ := F.paired d3 nh zp mp np pw
  have low := progressions ap bp tp (D:=D) (by linarith only [ab,nh,eq]) (td'.trans ra) (td'.trans rb)
  apply F.independent_of_large_gcd d3 nh dh _ h
  have zt := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0<x+1)) td'
  exact le_trans (b:=T^2) (by
    have sz := Nat.mul_le_mul_left (T^2) (show D≤3 by omega)
    linarith only [nh,eq,sz]) (Nat.pow_le_pow_left zt 2)

/-- In the exceptional jump branch the cofactor in the reduced
center multiplier must be larger than the square root of reduced V. -/
theorem jump_gap {t : ℕ} (jump : Jump (x+1) V N)
    (eq : away V=t^2) (dx : t ∣ x+1) (dv : away V ∣ away N)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨ t^3 < away N := by
  let X := x+1
  let P := 3^X.factorization 3
  have vp := away_pos (Nat.zero_lt_of_lt F.uvw.2.1)
  have tp : 0<t := by by_contra! bad;rw [show t=0 by omega] at eq;simp [eq] at vp
  have pp : 0<P := by unfold P;positivity
  have dt : 3 ∣ P := by
    have one : 1≤X.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by unfold X;omega)).mp
        (by rw [pow_one];exact jump.1)
    exact dvd_pow_self _ (by omega : X.factorization 3 ≠ 0)
  obtain ⟨D,hd⟩ := dv
  have n : N=(P*t)^2*D := by
    have u := split N
    rw [hd,eq,jump.2.2.1,mul_comm 2,pow_mul] at u
    rw [mul_pow,mul_assoc]
    exact u.symm
  have cp := (away_coprime (Nat.zero_lt_of_lt F.uvw.2.1)).of_dvd_left
    ((dvd_pow_self t (by decide : 2≠0)).trans eq.symm.dvd)
  have pd : P ∣ x+1 := Nat.ordProj_dvd _ _
  have div : P*t ∣ x+1 := (cp.symm.pow_left _).mul_dvd_of_dvd_of_dvd pd dx
  rcases lt_or_ge t D with lt|ge
  · right
    rw [hd,eq,pow_succ t 2]
    exact Nat.mul_lt_mul_of_pos_left lt (by positivity)
  exact .inl (F.gap_test (Nat.mul_pos pp tp) (dvd_mul_of_dvd_left dt _) div n
    (Nat.mul_le_mul (Nat.le_of_dvd pp dt) ge) h)

end Frame

#print axioms Frame.gap_test
#print axioms Frame.jump_gap
end ErdosWoods.Three.Benelux.Shared.Five
