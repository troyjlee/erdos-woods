import Three.BeneluxSeventhSteps

/-! # An eighth step forced by a short center

The two divisor tests rule out a negative eighth remainder. Its product
with the sixth remainder equals (g − 16384)² − 2²⁴ A. Transporting
this lower bound for g back through the preceding steps gives the
height estimate at degree fifteen.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh

def Safe : Prop :=
  ∀ g k : ℤ, 0<g → g%2=1 → 0<k → k%2=1 → 0<268435456-g*k →
    268435456-g*k ∣ (g-8192)^4 → 268435456-g*k ∣ (32768-k)^4 → cost g k = true

theorem height (safe : Safe) {A X f g : ℤ}
    (ap : 129≤A) (res : A%8=1) (fp : 7500<f)
    (gp : 0<g) (og : g%2=1) (cross : Crossing A f g) (gu : g<8*f+32768)
    (law : A*(f*g+16777216)=(g-4*f-16384)^2) (ht : A^6*(f-8)<8388608*X^2) :
    A^15<2^30*X^4 ∧ 2^24*A ≤ (g-16384)^2 ∧ (A+8)^15<2^31*X^4 := by
  have pa : 0<A := by omega
  have pf : 0<f := by omega
  have m : (g-4*f-16384)^2 ≤ (4*f+16384)^2 := by
    nlinarith only [mul_nonneg gp.le (sub_nonneg.mpr gu.le)]
  have a : A*g < 16*f+131072 := by
    apply lt_of_mul_lt_mul_left _ pf.le
    linarith only [m,law,ap]
  let k := 16*f+131072-(A+8)*g
  have r : (A+8)*g-16*f-131072= -k := by unfold k;ring
  have rel : f*k=A*16777216-(g-16384)^2 := by unfold k;linarith only [law]
  have kn : k≤0 := by
    by_contra! kp
    have ok : k%2=1 := by
      have h : ((A+8)*g)%2=1 := by rw [Int.mul_emod,og,show (A+8)%2=1 by omega];decide
      omega
    have eq : (f*g+16777216)*(268435456-g*k)=(g-8192)^4 := by
      unfold k
      linarith only [congrArg (fun v => g^2*v) law]
    have q : 0<268435456-g*k := by
      apply pos_of_mul_pos_right _ (show 0≤f*g+16777216 by positivity)
      rw [eq,show 4=2*2 by decide,pow_mul]
      exact pow_pos (sq_pos_of_ne_zero (by omega)) _
    have la : A*(268435456-g*k)=(-k-4*g+65536)^2 := by
      unfold k
      linarith only [law]
    have rev : 268435456-g*k ∣ (32768-k)^4 :=
      Turn.right_dvd (t:=8192) (u:=g) (k:=k) (A:=A) (by ring) (by linarith only [la])
    have hi := safe g k gp og kp ok q (by rw [←eq];exact dvd_mul_left _ _) rev
    rw [cross k r q la] at hi
    contradiction
  have ghigh : 2^24*A ≤ (g-16384)^2 := by
    linarith only [rel,mul_nonpos_of_nonneg_of_nonpos pf.le kn]
  have big : 16384<g := by
    by_contra! h
    have u := pow_le_pow_left₀ (sub_nonneg.mpr h) (show 16384-g≤16384 by omega) 2
    linarith only [u,ap,ghigh]
  have top : A^7*(g-16384)<2^27*X^2 := by
    linarith only [mul_lt_mul_of_pos_left (show A*(g-16384)<16*(f-8) by
      linarith only [a,ap]) (show 0<A^6 by positivity),ht]
  have bound : A^15<2^30*X^4 := by
    have h := pow_lt_pow_left₀ top (mul_nonneg (by positivity) (by omega)) (by decide : 2≠0)
    linarith only [h,mul_le_mul_of_nonneg_left ghigh (show 0≤A^14 by positivity)]
  refine ⟨bound,ghigh,?_⟩
  by_cases large : 256≤A
  · have p := pow_le_pow_left₀ (by positivity) (show 32*(A+8)≤33*A by omega) 15
    linarith only [p,bound,show 0≤X^4 by positivity]
  have gg : 60000<g := by
    by_contra! bad
    have h := pow_le_pow_left₀ (sub_nonneg.mpr big.le)
      (show g-16384≤60000-16384 by omega) 2
    linarith only [ghigh,h,ap]
  have improved : 5*2^24*A≤4*(g-1024)^2 := by
    linarith only [ghigh,gg,show A≤256 by omega]
  have t : A^7*(g-1024)<2^27*X^2 := by
    linarith only [mul_lt_mul_of_pos_left (show A*(g-1024)<16*(f-8) by
      linarith only [a,ap]) (show 0<A^6 by positivity),ht]
  have h := pow_lt_pow_left₀ t (mul_nonneg (by positivity) (by omega)) (by decide : 2≠0)
  have sc : 5*A^15 < 4*2^30*X^4 := by
    linarith only [h,mul_le_mul_of_nonneg_left improved (show 0≤A^14 by positivity)]
  have p := pow_le_pow_left₀ (by positivity) (show 16*(A+8)≤17*A by omega) 15
  linarith only [p,sc,show 0≤X^4 by positivity]

theorem limit (safe : Safe) {A X f g : ℤ}
    (ap : 8192≤A) (res : A%8=1) (short : 350*X^2 < A^7) (fp : 7500<f)
    (gp : 0<g) (og : g%2=1) (cross : Crossing A f g) (gu : g<8*f+32768)
    (law : A*(f*g+16777216)=(g-4*f-16384)^2) (ht : A^6*(f-8)<8388608*X^2) : False := by
  have h := (height safe (by omega) res fp gp og cross gu law ht).2.1
  have pa : 0<A := by omega
  have pf : 0<f := by omega
  have fle : f-8 < 23968*A := by
    apply lt_of_mul_lt_mul_left _ (show 0≤A^6 by positivity)
    linarith only [ht,short,show 0<A^7 by positivity]
  have gle : g<385000 := by
    have m : (g-4*f-16384)^2 ≤ (4*f+16384)^2 := by
      nlinarith only [mul_nonneg gp.le (sub_nonneg.mpr gu.le)]
    have a : A*g < 16*f+131072 := by
      apply lt_of_mul_lt_mul_left _ pf.le
      linarith only [m,law,ap]
    apply lt_of_mul_lt_mul_left _ pa.le
    linarith only [a,fle,ap]
  have m : (g-16384)^2≤(385000-16384)^2 := by
    nlinarith only [mul_nonneg (show 0≤385000-g by omega) (show 0≤385000+g-32768 by omega)]
  linarith only [h,ap,m]

#print axioms height
#print axioms limit
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
