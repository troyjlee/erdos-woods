import Three.BeneluxFourthNegative
import Three.BeneluxNineBound

/-!
# The odd-multiplier descent at the fourth remainder

For the smaller factor the remainders decrease. Oddness prevents
the fourth remainder from vanishing. Its positivity yields c³>4096b,
which reverses the comparison between A³ and b².
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem fourth {X A s b c : ℤ}
    (odd : A%2=1) (par : s%2=1) (bp : 0<b) (cp : 0<c)
    (h : (A+8)*s-b-24=X^2*8) (m : c=(A+8)*b-16*s+128)
    (law : A*(b*c+256)=(c-4*b-64)^2) :
    ∃ d : ℤ, d=(A+8)*c-16*b-512 ∧ 0<d ∧ d%2=1 ∧
      (b*c+256)*(c*d+4096)=(c-32)^4 ∧ 64<c ∧ 4096*b<c^3 := by
  let d := (A+8)*c-16*b-512
  have eq : (b*c+256)*(c*d+4096)=(c-32)^4 := by
    unfold d
    linarith only [congrArg (fun u : ℤ => c^2*u) law]
  have ob : b%2=1 := by
    have e := congrArg (·%2) h
    have u : (A+8)*s%2=1 := by rw [Int.mul_emod,par,show (A+8)%2=1 by omega];decide
    have f : X^2*8%2=0 := by omega
    omega
  have oc : c%2=1 := by
    have u : (A+8)*b%2=1 := by rw [Int.mul_emod,ob,show (A+8)%2=1 by omega];decide
    omega
  have od : d%2=1 := by
    have u : (A+8)*c%2=1 := by rw [Int.mul_emod,oc,show (A+8)%2=1 by omega];decide
    dsimp [d];omega
  have pd : 0<c*d+4096 := by
    apply pos_of_mul_pos_right _ (show 0≤b*c+256 by positivity)
    rw [eq]
    exact (pow_pos (sq_pos_of_ne_zero (by omega : c-32≠0)) 2 : 0<((c-32)^2)^2) |>.trans_eq
      (by ring)
  have dp : 0<d := by
    by_contra! no
    exact fourth_negative_of_pos bp cp (by omega : d<0) h m rfl eq pd
  have big : 64<c := by
    by_contra! small
    have a : (c-32)^2≤32^2 := by nlinarith only [cp,small]
    have e : (c-32)^4≤32^4 := by
      simpa only [←pow_mul] using pow_le_pow_left₀ (sq_nonneg _) a 2
    linarith only [e,eq,mul_pos bp cp,mul_pos cp dp,mul_pos (mul_pos bp cp) (mul_pos cp dp)]
  refine ⟨d,rfl,dp,od,eq,big,?_⟩
  apply lt_of_mul_lt_mul_right _ cp.le
  have u := pow_le_pow_left₀ (by omega : 0≤c-32) (by omega : c-32≤c) 4
  linarith only [eq,u,mul_pos cp dp,mul_pos (mul_pos bp cp) (mul_pos cp dp)]

private theorem descending {X A s b c : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 129≤A)
    (bp : 0<b) (sb : s<b^2) (bal : b*(X^2-1)=2*(s-4)^2-2*A)
    (eq : (b*s+16)*(b*c+256)=(b+8)^4) (cap : A*s≤8*X^2) :
    7*b<s ∧ c<b := by
  have sp : 0<s := by omega
  have t : 0<X^2-1 := by nlinarith only [high]
  have sm : 14*s < X^2-1 := by
    linarith only [lo,mul_le_mul_of_nonneg_right ap sp.le,cap]
  have f : 7*b<s := by
    apply lt_of_mul_lt_mul_right _ t.le
    linarith only [bal,lo,ap,mul_lt_mul_of_pos_left sm sp]
  refine ⟨f,?_⟩
  have low : 16≤b := by
    by_contra! n
    have sl : s≤256 := by nlinarith only [bp,n,sb]
    have z : 1≤b := by omega
    nlinarith only [lo,sl,high,bal,ap,mul_le_mul_of_nonneg_right z t.le]
  have e := pow_le_pow_left₀ (by omega : 0≤2*(b+8)) (by omega : 2*(b+8)≤3*b) 4
  by_contra! g
  have step : 7*b^2≤b*s+16 := by
    linarith only [mul_lt_mul_of_pos_left f bp]
  have st : b^2≤b*c := by linarith only [mul_le_mul_of_nonneg_left g bp.le]
  linarith only [eq,e,sq_nonneg (b^2),mul_le_mul step st (by positivity) (by positivity),mul_pos bp sp]

private theorem costs {A s b c : ℤ} (lo : 74≤s) (ap : 129≤A) (bp : 0<b)
    (first : A*(b*s+16)=(4*s-b-16)^2)
    (second : A*(b*c+256)=(c-4*b-64)^2)
    (sm : 7*b<s) (cb : c<b) (big : 64<c) (cube : 4096*b<c^3) :
    A*b<16*s ∧ A*c<16*b ∧ A^3<b^2 := by
  have sp : 0<s := by omega
  have pos : 0<A := by omega
  have cp : 0<c := by omega
  have x : A*b<16*s := by
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [ap,first,pow_le_pow_left₀ (by omega : 0≤4*s-b-16)
      (by omega : 4*s-b-16≤4*s) 2]
  have y : A*c<16*b := by
    apply lt_of_mul_lt_mul_right _ bp.le
    linarith only [ap,second,pow_le_pow_left₀ (by omega : 0≤4*b+64-c)
      (by omega : 4*b+64-c≤4*b) 2]
  refine ⟨x,y,?_⟩
  apply lt_of_mul_lt_mul_right _ bp.le
  linarith only [mul_lt_mul_of_pos_left cube (show 0<A^3 by positivity),
    pow_le_pow_left₀ (by positivity : 0≤A*c) y.le 3]

theorem odd_chain {X A s : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 129≤A)
    (odd : A%2=1) (par : s%2=1) (sm : s≤2*X^2+2)
    (eq : A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2) :
    ∃ b c d : ℤ, 0<b ∧ 64<c ∧ c<b ∧ 0<d ∧ d%2=1 ∧
      (A+8)*s-b-24=X^2*8 ∧ c=(A+8)*b-16*s+128 ∧ d=(A+8)*c-16*b-512 ∧
      (b*c+256)*(c*d+4096)=(c-32)^4 ∧ A*(c*d+4096)=(d-4*c+256)^2 ∧
      A^2*b<128*X^2 ∧ A*c<16*b ∧ A^3<b^2 := by
  have pos : 0<A := by omega
  have xp : 0<X := by omega
  have cap : A*s≤8*X^2 := by
    apply le_of_mul_le_mul_right _ (show 0<X^2-1 by nlinarith only [high])
    have sq := pow_le_pow_left₀ (by omega : 0≤2*X^2+2-s)
      (by omega : 2*X^2+2-s≤2*(X^2-1)) 2
    linarith only [eq,sq,ap,sq_nonneg X]
  obtain ⟨b,c,bp,cp,sb,h,bal,m⟩ := remainders high lo pos.le eq
  have first : A*(b*s+16)=(4*s-b-16)^2 := by
    linarith only [bal,congrArg (fun u : ℤ => b*u) h]
  have second : A*(b*c+256)=(c-4*b-64)^2 := by
    rw [m];linarith only [first]
  have eq₃ : (b*s+16)*(b*c+256)=(b+8)^4 := by
    rw [m]
    linarith only [congrArg (fun u : ℤ => b^2*u) first]
  obtain ⟨bs,cb⟩ := descending high lo ap bp sb bal eq₃ cap
  obtain ⟨d,n,dp,od,eq₄,big,cube⟩ := fourth odd par bp cp h m second
  obtain ⟨ab,ac,bigb⟩ := costs lo ap bp first second bs cb big cube
  have bound : A^2*b<128*X^2 := by
    linarith only [mul_lt_mul_of_pos_left ab pos,cap]
  have third : A*(c*d+4096)=(d-4*c+256)^2 := by
    rw [n];linarith only [second]
  exact ⟨b,c,d,bp,big,cb,dp,od,h,m,n,eq₄,third,bound,ac,bigb⟩

theorem odd_separation {X A s : ℤ} (high : 1000≤X) (lo : 74≤s) (ap : 200≤A)
    (odd : A%2=1) (par : s%2=1) (sm : s≤2*X^2+2)
    (eq : A*(2+s*(X^2-1))=2*(2*X^2+2-s)^2) :
    A^7<16384*X^4 := by
  have pos : 0<A := by omega
  obtain ⟨b,c,d,bp,_,_,_,_,_,_,_,_,_,bound,_,bigb⟩ :=
    odd_chain high lo (by omega) odd par sm eq
  linarith only [mul_lt_mul_of_pos_left bigb (show 0<A^4 by positivity),
    pow_le_pow_left₀ (by positivity : 0≤A^2*b) bound.le 2]

#print axioms odd_separation
end ErdosWoods.Three.Benelux.Dividing.Nine
