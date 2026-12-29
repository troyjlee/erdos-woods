import Three.BeneluxCubeEstimate

/-!
# First spacing bound for cubic quotients

Write a=b+d and B=A+h. The integer 3Ad-h(b-d) is strictly positive.
Its product with 3b²+3bd+d² is h(d²(2b+d)-3). This forces d to grow
at least linearly in A, and b at least quadratically.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Cube

private theorem first {A B a b : ℕ} (lt : A<B)
    (bp : 1<b) (eq : A*a^3+B=B*b^3+A) : b<a := by
  by_contra! e
  have f := Nat.mul_le_mul_left A (Nat.pow_le_pow_left e 3)
  have g := Nat.mul_lt_mul_of_pos_left lt (show 0 < b^3-1 by
    have := Nat.pow_le_pow_left (by omega : 2 ≤ b) 3;omega)
  have t := Nat.sub_add_cancel (show 1≤b^3 from Nat.one_le_pow _ _ (by omega))
  linarith only [f,g,eq,congrArg (fun z => z*A) t,congrArg (fun z => z*B) t]

private theorem increment {A h b d : ℕ} (bp : 1<b) (dp : 0<d)
    (hp : 1≤h) (hs : h≤2)
    (eq : A*(b+d)^3+(A+h)=(A+h)*b^3+A) :
    let Q := 3*b^2+3*b*d+d^2
    3*A*d ≤ 2*b ∧ (3*A*d+h*d)*Q + 3*h = h*b*Q + h*(d^2*(2*b+d)) ∧
      h*b+1 ≤ 3*A*d+h*d := by
  let Q := 3*b^2+3*b*d+d^2
  have q : 0<Q := by unfold Q; positivity
  have ratio : 3*A*d ≤ 2*b := by
    apply Nat.le_of_mul_le_mul_right (c:=b^2) _ (by positivity)
    linarith only [eq,Nat.mul_le_mul_right (b^3) hs,
      Nat.zero_le (A*b*d^2),Nat.zero_le (A*d^3),Nat.zero_le h]
  have carry : (3*A*d+h*d)*Q + 3*h = h*b*Q + h*(d^2*(2*b+d)) := by
    dsimp [Q]
    linarith only [eq]
  have pos : h*b+1 ≤ 3*A*d+h*d := by
    have he : 3 < d^2*(2*b+d) := by
      have f := Nat.mul_le_mul_right (2*b+d) (show 1 ≤ d^2 from Nat.one_le_pow _ _ dp)
      omega
    have he' := Nat.mul_lt_mul_of_pos_left he (by omega : 0<h)
    have : h*b*Q < (3*A*d+h*d)*Q := by linarith only [he',carry]
    exact Nat.mul_lt_mul_right q |>.mp this
  exact ⟨ratio,carry,pos⟩

theorem spacing {A B a b : ℕ} (ap : 1≤A) (lt : A<B) (gap : B≤A+2)
    (bp : 1<b) (eq : A*a^3+B=B*b^3+A) : A^2 ≤ 2*b := by
  have ba := first lt bp eq
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ba.le
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have hp : 1≤h := by omega
  have hs : h≤2 := by omega
  have dp : 1≤d := by omega
  let Q := 3*b^2+3*b*d+d^2
  obtain ⟨ratio,carry,pos⟩ := increment bp dp hp hs eq
  change (3*A*d+h*d)*Q + 3*h = h*b*Q + h*(d^2*(2*b+d)) at carry
  have bd : d ≤ b := by linarith only [Nat.mul_le_mul_right d ap,ratio]
  have mid : b ≤ 4*d^2 := by
    have g := Nat.mul_le_mul_right Q pos
    have hs1 := Nat.mul_le_mul hs (Nat.mul_le_mul_left (d^2) (show 2*b+d≤3*b by omega))
    apply Nat.le_of_mul_le_mul_left (c:=3*b) _ (by positivity)
    unfold Q at *
    linarith only [g,carry,hs1,Nat.zero_le (b*d),Nat.zero_le (d^2),Nat.zero_le h,
      Nat.zero_le (b*d^2)]
  apply Nat.le_of_mul_le_mul_right (c:=d^2) _ (by positivity)
  linarith only [Nat.pow_le_pow_left ratio 2,Nat.mul_le_mul_left b mid,
    Nat.zero_le (b*d^2)]

private theorem second {A h T d K : ℕ} (ap : 4 ≤ A) (hp : 0 < h) (hs : h ≤ 2)
    (tp : 12 ≤ T) (_dp : 0 < d) (kp : 0 < K)
    (gap : 3*A*d ≤ T) (lin : 2*K+h*T = 3*(2*A+h)*d)
    (rel : K*(3*T^2+d^2)+12*h=4*h*T*d^2) : A^2 < 6*d := by
  have bound : A*K ≤ d := by
    apply Nat.le_of_mul_le_mul_right (c:=3*T^2) _ (by positivity)
    have e := Nat.mul_le_mul_right A rel.le
    have f := Nat.mul_le_mul_right (T*d^2*A) hs
    have g := Nat.mul_le_mul_right (T*d) gap
    linarith only [e,f,g,Nat.zero_le (d^2*K*A),Nat.zero_le (h*A),Nat.zero_le (d*T^2)]
  have le : h*d^2 ≤ K*T := by
    have a : d ≤ T := le_trans (by nlinarith) gap
    have b := Nat.mul_le_mul_left K (Nat.pow_le_pow_left a 2)
    by_contra! bad
    linarith only [Nat.mul_le_mul_right T (show K*T+1 ≤ h*d^2 by omega),rel,b,hs,tp]
  let m := 2*A+h
  have id : 9*m*K*d*T + h*K*d^2 + 12*h^2 = 4*h^2*d*d*T + 6*K^2*T := by
    dsimp only [m]
    linarith only [congrArg (fun z => 3*K*T*z) lin,congrArg (fun z => h*z) rel]
  have pos : 4*h^2*d < 9*m*K := by
    by_contra! bad
    have g := Nat.mul_le_mul_right (d*T) bad
    have b := Nat.mul_le_mul_right K le
    have low : 12 ≤ K^2*T :=
      tp.trans (le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ kp))
    linarith only [id,g,b,low,Nat.pow_le_pow_left hs 2]
  have lt : d < 6*K^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    have e := Nat.mul_le_mul_right (d*T) (show 4*h^2*d+1 ≤ 9*m*K from pos)
    linarith only [e,id,Nat.zero_le (h*K*d^2),show 0 < h^2 by positivity]
  apply Nat.lt_of_mul_lt_mul_right (a:=d)
  have e := Nat.mul_lt_mul_of_pos_right lt (by positivity : 0<A^2)
  linarith only [e,Nat.pow_le_pow_left bound 2]

theorem second_spacing {A B a b : ℕ} (ap : 4≤A) (lt : A<B) (gap : B≤A+2)
    (bp : 1<b) (eq : A*a^3+B=B*b^3+A) : A^3 < 4*b := by
  have prior := spacing (by omega) lt gap bp eq
  have ba := first lt bp eq
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ba.le
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have hp : 1≤h := by omega
  have hs : h≤2 := by omega
  have dp : 1≤d := by omega
  let Q := 3*b^2+3*b*d+d^2
  obtain ⟨ratio,carry,pos⟩ := increment bp dp hp hs eq
  change (3*A*d+h*d)*Q + 3*h = h*b*Q + h*(d^2*(2*b+d)) at carry
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le (show h*b ≤ 3*A*d+h*d by omega)
  have tp : 12 ≤ 2*b+d := by
    have := Nat.pow_le_pow_left ap 2
    omega
  have strong : A^2 < 6*d := by
    apply second (T:=2*b+d) (K:=K) ap hp hs tp dp (by omega) (by omega)
    · linarith only [hK]
    · dsimp only [Q] at *
      linarith only [carry,congrArg (fun t => t*(3*b^2+3*b*d+d^2)) hK]
  linarith only [Nat.mul_lt_mul_of_pos_right strong (show 0<A by omega),ratio]

#print axioms second_spacing
end ErdosWoods.Three.Benelux.Cube
