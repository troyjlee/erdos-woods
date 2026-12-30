import Three.BeneluxQuarticOffset
import Three.BeneluxLastClash

/-!
# The fifteenth power of the parameter cannot contain either factor

Write L = 2X²+2−s. If V divides A¹⁵, then L divides A⁸ since L² = AV.
The signed quotient k = A⁸/L is bounded using the height inequality.
Completing the square and removing a factor A⁸ gives
z² = A⁸ + 16A⁷ − 8k. The fourth-degree approximation then leaves only
the offsets already checked by the kernel.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem polynomial_bounds {A : ℤ} (ap : 129≤A) :
    0<approxFour A ∧ (approxFour A)^2 < A^8+16*A^7-648*A^3 ∧
    A^2*(A^8+16*A^7+648*A^3) < (A*approxFour A+30000)^2 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  unfold approxFour
  rw [show A=q+129 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem near_square {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤81*A^3) (dvd : k∣A^8) (eq : z^2=A^8+16*A^7-8*k) : False := by
  obtain ⟨fp,lo,hi⟩ := polynomial_bounds ap
  obtain ⟨l,u⟩ := abs_le.mp lim
  have pos : 0<A := by omega
  have lower : approxFour A < |z| := by
    by_contra! bad
    have h := pow_le_pow_left₀ (abs_nonneg z) bad 2
    rw [sq_abs] at h
    linarith only [eq,h,lo,u]
  have upper : A*(|z|-approxFour A)≤30000 := by
    by_contra! bad
    have d : A*approxFour A+30000≤A*|z| := by linarith only [bad]
    have h := pow_le_pow_left₀ (by positivity) d 2
    rw [mul_pow A |z|,sq_abs] at h
    have bound : z^2≤A^8+16*A^7+648*A^3 := by linarith only [l,eq]
    linarith only [hi,h,mul_le_mul_of_nonneg_left bound (sq_nonneg A)]
  apply offset_exclusion ap res (sub_pos.mpr lower) upper
  rw [add_sub_cancel,sq_abs,show A^8+16*A^7-z^2=8*k by linarith only [eq]]
  exact mul_dvd_mul_left 8 dvd

theorem parameter_ninth_lower {A X V : ℤ} (ap : 129≤A)
    (ht : 210*A^5<32768*X^2) (low : 4*X^4≤(A+8)*V) (vp : 0<V) :
    A^9<6561*V := by
  have pos : 0<A := by omega
  have a := pow_le_pow_left₀ (by positivity) ht.le 2
  have limit : 129*(A+8)≤137*A := by omega
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [a,low,mul_le_mul_of_nonneg_right limit vp.le,mul_pos pos vp]

theorem no_parameter_power {A X V s : ℤ} (ap : 129≤A) (res : A%8=1)
    (ht : 210*A^5<32768*X^2) (low : 4*X^4≤(A+8)*V) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V) :
    ¬ V ∣ A^15 := by
  intro dvd
  have pos : 0<A := by omega
  have h : (2*X^2+2-s)^2∣(A^8)^2 := by
    rw [e,←pow_mul,show 8*2=15+1 by decide,pow_succ']
    exact mul_dvd_mul_left A dvd
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  have kv : k^2*V=A^15 := by
    have g := congrArg (fun u : ℤ => u^2) hk
    rw [mul_pow,e] at g
    apply mul_left_cancel₀ pos.ne'
    linarith only [g]
  have lim : |k|≤81*A^3 := by
    by_contra! bad
    have p := pow_le_pow_left₀ (by positivity) bad.le 2
    rw [sq_abs] at p
    have a := parameter_ninth_lower ap ht low vp
    linarith only [mul_lt_mul_of_pos_right a (show 0<A^6 by positivity),
      mul_le_mul_of_nonneg_right p vp.le,kv]
  have id : (4*k*X^2-A^8)^2=A^8*(A^8+16*A^7-8*k) := by
    linarith only [congrArg (fun a : ℤ => 8*k^2*a) v,
      congrArg (fun a : ℤ => 8*k*(X^2-1)*a) hk,kv]
  have dv : (A^4)^2∣(4*k*X^2-A^8)^2 := by
    rw [id,←pow_mul]
    exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  apply near_square (z:=z) ap res lim (by rw [hk];exact dvd_mul_left _ _)
  rw [hz,mul_pow,←pow_mul] at id
  exact mul_left_cancel₀ (by positivity : A^8≠0) id

#print axioms near_square
#print axioms no_parameter_power
end ErdosWoods.Three.Benelux.Dividing.Nine
