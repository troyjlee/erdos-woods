import Three.BeneluxEndsPair

/-!
# Two integer quotients from ninth powers at both endpoints

Let u and v be the signed remainders at X and −X, and put Z = X².
Then P = (v−u)/X and K = (u+v−988+2s)/Z are integers. The
combination H = 10K−P cancels the largest term in Z.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ninth

def pNum (Z s : ℤ) := 3504+1488*Z+144*Z^2 +
  s*(-64+3056*Z+1040*Z^2+80*Z^3)-s^2*(4+1020*Z)

def hNum (Z s : ℤ) := 22576+4432*Z+16*Z^2 +
  s*(-2176+17424*Z+2640*Z^2)-s^2*(276+8860*Z)+20*s^3*(Z-1)

def iNum (Z s : ℤ) := 1146896+225712*Z+816*Z^2 +
  s*(-107472+885632*Z+134464*Z^2)-s^2*(14140+447684*Z)-1024*s^3

def quotient8 (z : ℤ) := z^6-9*z^5+37*z^4-93*z^3+163*z^2-219*z+247
def num8 (z s : ℤ) := 4*quotient8 z - 2*s*(1-255*z)

private theorem reduce8 {z s b : ℤ} (e : 2*(z-1)^8 = factor z s*b) :
    ∃ t : ℤ, t*factor z s=num8 z s := by
  refine ⟨2*quotient8 z-s*b,?_⟩
  unfold num8 quotient8
  unfold factor at e ⊢
  linarith only [congrArg (fun a : ℤ => s*a) e]

private theorem parity {X s : ℤ} (ev : 2 ∣ s*(X^2-1)) :
    4 ∣ s^2*(X^2-1) := by
  by_cases h : 2∣s
  · obtain ⟨k,rfl⟩ := h
    exact ⟨k^2*(X^2-1),by ring⟩
  have e : 2 ∣ X^2-1 := by
    obtain ⟨b,hb⟩ := ev
    have hodd : 2 ∣ s-1 := by omega
    obtain ⟨j,hj⟩ := hodd
    exact ⟨b-j*(X^2-1),by linarith only [hb,congrArg (fun t : ℤ => t*(X^2-1)) hj]⟩
  have a : 2 ∣ X-1 := by
    rcases Int.even_or_odd X with ⟨k,rfl⟩|⟨k,rfl⟩
    · obtain ⟨t,ht⟩ := e
      ring_nf at ht
      omega
    omega
  obtain ⟨k,hk⟩ := a
  rw [show X=2*k+1 by omega]
  exact ⟨s^2*(k^2+k),by ring⟩

theorem pair {X s : ℤ} (high : 1000≤X) (ev : 2 ∣ s*(X^2-1))
    (left : 2+s*X*(X+1) ∣ 2*(X-1)^8) (right : 2+s*X*(X-1) ∣ 2*(X+1)^8) :
    ∃ P K S : ℤ, P*den (X^2) s=pNum (X^2) s ∧
      (10*K-P)*den (X^2) s=hNum (X^2) s ∧
      S-988+2*s=X^2*K ∧
      s*(S-1020)-(2+s*X^2)*P= -72*(X^2)^2-744*X^2-1752 := by
  obtain ⟨a,l⟩ := left
  obtain ⟨b,r⟩ := right
  obtain ⟨u,hu⟩ := reduce8 (z:=X) (s:=s) (b:=a) l
  obtain ⟨v,hv⟩ := reduce8 (z:=-X) (s:=s) (b:=b) (by unfold factor;linarith only [r])
  obtain ⟨k,hk⟩ := parity ev
  let Z := X^2
  let S := u+v
  have nz : X≠0 := by omega
  have nn : Z≠0 := pow_ne_zero _ nz
  have q : den Z s = 4+4*Z*(s+k) := by
    unfold den Z
    linarith only [congrArg (fun t : ℤ => X^2*t) hk]
  have d : X*(v-u)*den Z s = Z*pNum Z s := by
    have e := congrArg (fun t : ℤ => t*X*factor (-X) s) hu
    have f := congrArg (fun t : ℤ => t*X*factor X s) hv
    unfold factor num8 quotient8 at e f
    unfold Z den pNum
    linarith only [e,f]
  have sh : S*den Z s = 3952+2608*Z+592*Z^2+16*Z^3 +
      s*(-8+3728*Z+2048*Z^2+368*Z^3+8*Z^4)-1024*s^2*Z := by
    have e := congrArg (fun t : ℤ => t*factor (-X) s) hu
    have f := congrArg (fun t : ℤ => t*factor X s) hv
    unfold factor num8 quotient8 at e f
    unfold Z S den
    linarith only [e,f]
  have dp : Z ∣ X*(v-u) := by
    refine ⟨876+372*Z+36*Z^2+s*(-16+764*Z+260*Z^2+20*Z^3)-
      s^2*(1+255*Z)-X*(v-u)*(s+k),?_⟩
    rw [q] at d
    unfold pNum at d
    linarith only [d]
  obtain ⟨P,p⟩ := dp
  have dk : Z ∣ S-988+2*s := by
    refine ⟨652+148*Z+4*Z^2+s*(932+512*Z+92*Z^2+2*Z^3)-256*s^2-S*(s+k),?_⟩
    rw [q] at sh
    linarith only [sh]
  obtain ⟨K,c⟩ := dk
  have eq : P*den Z s = pNum Z s := by
    rw [p,mul_assoc] at d
    exact mul_left_cancel₀ nn d
  refine ⟨P,K,S,eq,?_,c,?_⟩
  · change (10*K-P)*den Z s=hNum Z s
    apply mul_left_cancel₀ nn
    have i := congrArg (fun t : ℤ => t*den Z s) c
    have j := congrArg (fun t : ℤ => Z*t) eq
    unfold den at i j sh ⊢
    unfold pNum at j
    unfold hNum
    linarith only [i,j,sh]
  have t : v-u=X*P := by
    apply mul_left_cancel₀ nz
    unfold Z at p
    linarith only [p]
  apply mul_left_cancel₀ nz
  unfold S
  unfold factor num8 quotient8 at hu hv
  linarith only [hu,hv,congrArg (fun a : ℤ => (2+s*X^2)*a) t]

theorem combine {Z s P H : ℤ} (p : P*den Z s=pNum Z s) (h : H*den Z s=hNum Z s) :
    (s*P-80*Z-1120+51*H)*den Z s=iNum Z s := by
  unfold den hNum at h
  unfold den pNum at p
  unfold den iNum
  linarith only [congrArg (fun a : ℤ => s*a) p,h]

#print axioms pair
#print axioms combine
end ErdosWoods.Three.Benelux.Dividing.Ends.Ninth
