import Three.BeneluxQuarticBarrier
import Three.BeneluxFifthDivisors

/-!
# A fifth-degree comparison at the seventeenth power

With k = A⁹/(2X²+2−s), completing the square gives
z² = A¹⁰+16A⁹−8kA. The factor A on the right forces A ∣ u²
for the offset 2u in the approximation to |z|.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Fifth

private theorem bounds {A : ℤ} (ap : 129≤A) :
    0<mainPart A+25900 ∧ (mainPart A+25900)^2 < A^10+16*A^9-648*A^5 ∧
    A^10+16*A^9+648*A^5 < (mainPart A+29000)^2 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  unfold mainPart
  rw [show A=q+129 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

private theorem offset {A z k : ℤ} (res : A%8=1)
    (eq : z^2=A^10+16*A^9-8*k*A) :
    ∃ u : ℤ, |z|=mainPart A+2*u ∧ A∣u^2 := by
  have a : A%2=1 := by omega
  have p (n : ℕ) : A^n%2=1 := by
    induction n with
    | zero => rw [pow_zero];decide
    | succ n ih => rw [pow_succ,Int.mul_emod,a,ih];decide
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq,mul_assoc 8];have := p 10;omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  obtain ⟨u,e⟩ : (2:ℤ)∣|z|-mainPart A := by unfold mainPart;have := p 5;omega
  have he : |z|=mainPart A+2*u := by omega
  refine ⟨u,he,?_⟩
  let b := A^4+8*A^3-32*A^2+256*A-2560
  have z0 : |z|=A*b+2*u := by rw [he];unfold mainPart b;ring
  have ds : A∣4*u^2 := by
    refine ⟨A^9+16*A^8-8*k-b*(A*b+4*u),?_⟩
    have t := (sq_abs z).trans eq
    rw [z0] at t
    linarith only [t]
  obtain ⟨j,r⟩ : (4:ℤ)∣A-1 := by omega
  convert dvd_sub (dvd_mul_right A (u^2)) (dvd_mul_of_dvd_right ds j) using 1
  linarith only [congrArg (fun q : ℤ => q*u^2) r]

theorem near_square {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤81*A^4) (dvd : k∣A^9) (eq : z^2=A^10+16*A^9-8*k*A) : False := by
  obtain ⟨fp,lo,hi⟩ := bounds ap
  obtain ⟨l,u⟩ := abs_le.mp lim
  obtain ⟨m,h,d⟩ := offset res eq
  have pos : 0<A := by omega
  have lower : 12950≤m := by
    by_contra! bad
    have f := pow_le_pow_left₀ (abs_nonneg z) (show |z|≤mainPart A+25900 by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,lo,mul_le_mul_of_nonneg_right u pos.le]
  have upper : m≤14500 := by
    by_contra! bad
    have f := pow_le_pow_left₀ (by omega : 0≤mainPart A+29000)
      (show mainPart A+29000≤|z| by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,hi,mul_le_mul_of_nonneg_right l pos.le]
  apply exclusion lower upper ap res d
  rw [←h,sq_abs,show A^10+16*A^9-z^2=8*(k*A) by linarith only [eq],pow_succ A 9]
  exact mul_dvd_mul_left 8 (mul_dvd_mul_right dvd A)

theorem no_parameter_power {A X V s : ℤ} (ap : 129≤A) (res : A%8=1)
    (ht : 210*A^5<32768*X^2) (low : 4*X^4≤(A+8)*V) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V) :
    ¬ V ∣ A^17 := by
  intro dvd
  have pos : 0<A := by omega
  have h : (2*X^2+2-s)^2∣(A^9)^2 := by
    rw [e,←pow_mul,show 9*2=17+1 by decide,pow_succ']
    exact mul_dvd_mul_left A dvd
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  have kv : k^2*V=A^17 := by
    have g := congrArg (fun u : ℤ => u^2) hk
    rw [mul_pow,e] at g
    apply mul_left_cancel₀ pos.ne'
    linarith only [g]
  have lim : |k|≤81*A^4 := by
    by_contra! bad
    have p := pow_le_pow_left₀ (by positivity) bad.le 2
    rw [sq_abs] at p
    have a := parameter_ninth_lower ap ht low vp
    linarith only [mul_lt_mul_of_pos_right a (show 0<A^8 by positivity),
      mul_le_mul_of_nonneg_right p vp.le,kv]
  have id : (4*k*X^2-A^9)^2=A^8*(A^10+16*A^9-8*k*A) := by
    linarith only [congrArg (fun a : ℤ => 8*k^2*a) v,
      congrArg (fun a : ℤ => 8*k*(X^2-1)*a) hk,kv]
  have dv : (A^4)^2∣(4*k*X^2-A^9)^2 := by
    rw [id,←pow_mul]
    exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  apply near_square (z:=z) ap res lim (by rw [hk];exact dvd_mul_left _ _)
  rw [hz,mul_pow,←pow_mul] at id
  exact mul_left_cancel₀ (by positivity : A^8≠0) id

#print axioms near_square
#print axioms no_parameter_power
end ErdosWoods.Three.Benelux.Dividing.Nine.Fifth
