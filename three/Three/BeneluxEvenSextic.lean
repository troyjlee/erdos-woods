import Three.BeneluxRegularMove

/-! # Sextic obstruction for the regular branch -/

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

private def P (t : ℤ) := t^6+t^5+5*t^4+4*t^3+6*t^2+3*t+1
private def Q (t : ℤ) := 16*t^3+8*t^2+38*t+13

private theorem gap16 {n : ℕ} {h : ℤ} (hp : 0≤h)
    (l : h^2<256*(n:ℤ)^2) (u : 256*(n:ℤ)^2<(h+1)^2) : False := by
  rcases le_or_gt (16*(n:ℤ)) h with a|a
  · nlinarith only [l,pow_le_pow_left₀ (by positivity) a 2]
  nlinarith only [u,pow_le_pow_left₀ (by omega : 0≤h+1)
    (show h+1≤16*(n:ℤ) by omega) 2]

private theorem sextic {n : ℕ} {t : ℤ} (ht : 4≤t ∨ t≤ -4)
    (e : (n:ℤ)^2=P t) : False := by
  rcases ht with hp|hn
  · by_cases h : t=4
    · rw [h] at e
      norm_num [P] at e
      apply gap (n:=n) (h:=164) <;> zify <;> linarith only [e]
    obtain ⟨z,hz,ez⟩ : ∃ z : ℤ, 0≤z ∧ t=z+5 := ⟨t-5,by omega,by omega⟩
    apply gap16 (n:=n) (h:=Q t-1)
    · rw [ez];unfold Q;ring_nf;positivity
    · rw [e,ez]; apply sub_pos.mp; unfold P Q; ring_nf; positivity
    rw [e,ez];apply sub_pos.mp;unfold P Q; ring_nf; positivity
  obtain ⟨z,hz,ez⟩ : ∃ z : ℤ, 0≤z ∧ t= -z-4 := ⟨-t-4,by omega,by omega⟩
  apply gap16 (n:=n) (h:= -Q t-1)
  · rw [ez];unfold Q;ring_nf;positivity
  · rw [e,ez];apply sub_pos.mp;unfold P Q; ring_nf; positivity
  rw [e,ez];apply sub_pos.mp;unfold P Q; ring_nf; positivity

theorem fifteenth {R S t : ℕ} (sn : 1<S) (ht4 : 4≤t) (cop : R.Coprime S)
    (e : (R^2)^2+t=(S^2)^2+t*(R^2)*(S^2)) :
    t^7<S^2 ∧ t^8<R^2 := by
  have ht : 0<t := by omega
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
  obtain ⟨i,j,f,g,ip,jp,ic,id⟩ := move zh ht bc bd
  have jh : 1<j := by
    by_contra! h
    rw [show j=1 by omega] at id g
    rcases terminal ip id with l|l
    · rw [l] at f g
      rw [n,u,v,f,g] at m
      apply sextic (n:=R) (t:=(t:ℤ)) (by omega)
      zify at m
      unfold P
      linarith only [m]
    rw [u,v,f,g,←l] at n
    apply sextic (n:=S) (t:= -((i:ℤ)+1)) (by omega)
    zify at n
    unfold P
    linarith only [n]
  obtain ⟨d,w,ll,o,dp,wp,_,_⟩ := move jh ht ic id
  have h : t<j := by nlinarith only [o,wp,Nat.mul_le_mul_left t dp]
  have l : t^2 < i := by nlinarith only [ll,dp,Nat.mul_lt_mul_of_pos_left h ht]
  have zz : t^3<z := by nlinarith only [g,jp,Nat.mul_lt_mul_of_pos_left l ht]
  have bb : t^4<b := by nlinarith only [f,ip,Nat.mul_lt_mul_of_pos_left zz ht]
  have p : t^5<a := by nlinarith only [v,zp,Nat.mul_lt_mul_of_pos_left bb ht]
  have y : t^6<r := by nlinarith only [u,bp,Nat.mul_lt_mul_of_pos_left p ht]
  have q : t^7<S^2 := by nlinarith only [n,ap,Nat.mul_lt_mul_of_pos_left y ht]
  have w : t^8<R^2 := by nlinarith only [m,rp,Nat.mul_lt_mul_of_pos_left q ht]
  exact ⟨q,w⟩

#print axioms fifteenth
end ErdosWoods.Three.Benelux.Regular
