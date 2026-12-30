import Three.BeneluxMassWindow

/-! # Cleared rational approximations at orders seven through nine -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass

/-- A polynomial within 3D/2 in squared distance leaves an error in the
linear correction. Parity forces the two square roots at least two apart. -/
private theorem shift {D F P k z : ℤ} (dp : 0<D) (le : D≤P) (off : (16:ℤ)∣P^2-F)
    (approx : 2*|P^2-F|<3*D) (ok : k%2=1) (ez : z^2=F-8*k) :
    D < 16*|k| := by
  have ne : P≠|z| := by
    intro h
    rw [h,sq_abs,ez] at off
    omega
  have par : P%2=|z|%2 := by
    have g (x : ℤ) : x^2%2=x%2 := by
      rw [sq,Int.mul_emod]
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide
    rw [←g P,←g |z|,sq_abs]
    omega
  have dist := le_abs_self (P^2-F)
  have dist' := neg_le_abs (P^2-F)
  have sum := add_nonneg (show 0≤P by omega) (abs_nonneg z)
  rcases lt_or_gt_of_ne ne with h|h
  · have t := mul_le_mul_of_nonneg_right (show P+2≤|z| by omega) sum
    linarith only [t,approx,dist',ez,sq_abs z,neg_le_abs k,le,abs_nonneg z]
  have t := mul_le_mul_of_nonneg_right (show |z|+2≤P by omega) sum
  linarith only [t,approx,dist,ez,sq_abs z,le_abs_self k,le,abs_nonneg z]

private theorem cleared {A X V s D b P : ℤ} (ap : 0<A) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V)
    (dp : 0<D) (odd : D%2=1) (eq : D=A*b) (dvd : A*V∣D^4)
    (le : D≤P) (off : (16:ℤ)∣P^2-(D^2+16*A*b^2))
    (approx : 2*|P^2-(D^2+16*A*b^2)| < 3*D) :
    A*V < 256*D^2 := by
  have h : (2*X^2+2-s)^2∣(D^2)^2 := by rw [e,←pow_mul];exact dvd
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  have ok : k%2=1 := by
    have g : D^2%2=1 := by rw [sq,Int.mul_emod,odd];decide
    rw [hk,Int.mul_emod] at g
    by_contra! bad
    rw [show k%2=0 by omega,mul_zero] at g
    contradiction
  have kv : k^2*V=A^3*b^4 := by
    have g := congrArg (fun u : ℤ => u^2) hk
    rw [mul_pow (2*X^2+2-s),e,eq] at g
    apply mul_left_cancel₀ ap.ne'
    linarith only [g]
  have id : (4*k*X^2-D^2)^2=D^2*(D^2+16*A*b^2-8*k) := by
    have u := congrArg (fun z : ℤ => 8*k*(X^2-1)*z) hk
    rw [eq] at u ⊢
    linarith only [congrArg (fun a : ℤ => 8*k^2*a) v,u,kv]
  have dv : D^2∣(4*k*X^2-D^2)^2 := by rw [id];exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  rw [hz,mul_pow] at id
  have l := shift dp le off approx ok (mul_left_cancel₀ (by positivity : D^2≠0) id)
  have u := pow_lt_pow_left₀ l dp.le (by decide : 2≠0)
  rw [mul_pow,sq_abs] at u
  have t := mul_lt_mul_of_pos_right u (show 0<A*V by positivity)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  rw [eq] at t ⊢
  linarith only [t,congrArg (fun x : ℤ => A*x) kv]

private theorem parity {D b A P t : ℤ} (r : P=D+8*t) :
    (16:ℤ)∣P^2-(D^2+16*A*b^2) := by
  rw [r]
  exact ⟨D*t+4*t^2-A*b^2,by ring⟩

private theorem odd_pow {A : ℤ} (oa : A%2=1) (n : ℕ) : A^n%2=1 := by
  induction n with
  | zero => rw [pow_zero];decide
  | succ n ih => rw [pow_succ,Int.mul_emod,oa,ih];decide

private theorem expand7 {A : ℤ} (ap : 129≤A) :
    A^7<root7 A ∧ A^14+16*A^13 < (root7 A)^2 ∧
    (root7 A)^2 < A^14+16*A^13+112459776*A^6 := by
  let t := A-129
  have tp : 0≤t := by unfold t;omega
  unfold root7
  rw [show A=t+129 by unfold t;ring]
  refine ⟨sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem clear7 {A X V s H : ℤ} (ap : 129≤A) (oa : A%2=1) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V)
    (hp : 0<H) (oh : H%2=1) (dvd : V∣H^4*A^27) :
    A<2^27*H ∨ V<256*H^2*A^13 := by
  by_cases h : A<2^27*H
  · exact .inl h
  right
  obtain ⟨p,l,u⟩ := expand7 ap
  have pa : 0<A := by omega
  have a : A*V<256*(H*A^7)^2 := by
    apply cleared (b:=H*A^6) (P:=H*root7 A) pa vp v e (by positivity) _ (by ring) _
      (mul_le_mul_of_nonneg_left p.le hp.le)
    · apply parity (t:=H*(A^6-4*A^5+32*A^4-320*A^3+3584*A^2-43008*A+540672))
      unfold root7;ring
    · rw [abs_of_pos (by linarith only [mul_lt_mul_of_pos_left l (by positivity : 0<H^2)])]
      linarith only [mul_lt_mul_of_pos_left u (by positivity : 0<H^2),
        mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity : 0≤H*A^6),
        show 0<H^2*A^6 by positivity]
    · rw [Int.mul_emod,oh,odd_pow oa];decide
    rw [show (H*A^7)^4=A*(H^4*A^27) by ring]
    exact mul_dvd_mul_left A dvd
  apply lt_of_mul_lt_mul_left _ pa.le
  linarith only [a]

def root8 (A : ℤ) : ℤ := A*root7 A-56229888

private theorem expand8 {A : ℤ} (ap : 129≤A) :
    A^8<root8 A ∧ (root8 A)^2 < A^16+16*A^15 ∧
    A^16+16*A^15 < (root8 A)^2+1499463680*A^7 := by
  let t := A-129
  have tp : 0≤t := by unfold t;omega
  unfold root8 root7
  rw [show A=t+129 by unfold t;ring]
  refine ⟨sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem clear8 {A X V s : ℤ} (ap : 129≤A) (oa : A%2=1) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V) (dvd : V∣A^31) :
    A<2^30 ∨ V<256*A^15 := by
  by_cases h : A<2^30
  · exact .inl h
  right
  obtain ⟨p,l,u⟩ := expand8 ap
  have pa : 0<A := by omega
  have a : A*V<256*(A^8)^2 := by
    apply cleared (b:=A^7) (P:=root8 A) pa vp v e (by positivity)
      (odd_pow oa 8) (by ring) _ p.le
    · apply parity (t:=A^7-4*A^6+32*A^5-320*A^4+3584*A^3-43008*A^2+540672*A-7028736)
      unfold root8 root7;ring
    · rw [abs_of_neg (by linarith only [l])]
      linarith only [u,mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity : 0≤A^7),
        show 0<A^7 by positivity]
    rw [show (A^8)^4=A*A^31 by ring]
    exact mul_dvd_mul_left A dvd
  apply lt_of_mul_lt_mul_left _ pa.le
  linarith only [a]

def root9 (A : ℤ) : ℤ := A*root8 A+749731840

private theorem expand9 {A : ℤ} (ap : 129≤A) :
    A^9<root9 A ∧ A^18+16*A^17 < (root9 A)^2 ∧
    (root9 A)^2 < A^18+16*A^17+20392706048*A^8 := by
  let t := A-129
  have tp : 0≤t := by unfold t;omega
  unfold root9 root8 root7
  rw [show A=t+129 by unfold t;ring]
  refine ⟨sub_pos.mp ?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem clear9 {A X V s : ℤ} (ap : 129≤A) (oa : A%2=1) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V) (dvd : V∣A^35) :
    A<2^34 ∨ V<256*A^17 := by
  by_cases h : A<2^34
  · exact .inl h
  right
  obtain ⟨p,l,u⟩ := expand9 ap
  have pa : 0<A := by omega
  have a : A*V<256*(A^9)^2 := by
    apply cleared (b:=A^8) (P:=root9 A) pa vp v e (by positivity)
      (odd_pow oa 9) (by ring) _ p.le
    · apply parity (t:=A^8-4*A^7+32*A^6-320*A^5+3584*A^4-43008*A^3+
        540672*A^2-7028736*A+93716480)
      unfold root9 root8 root7;ring
    · rw [abs_of_pos (by linarith only [l])]
      linarith only [u,mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity : 0≤A^8),
        show 0<A^8 by positivity]
    rw [show (A^9)^4=A*A^35 by ring]
    exact mul_dvd_mul_left A dvd
  apply lt_of_mul_lt_mul_left _ pa.le
  linarith only [a]

theorem linear7 {A X V s H : ℤ} (ap : 129≤A) (oa : A%2=1) (vp : 0<V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V)
    (height : (A+8)^8 < 2^31*X^2) (low : 4*X^4≤(A+8)*V)
    (hp : 0<H) (oh : H%2=1) (dvd : V∣H^4*A^27) :
    A<2^34*H := by
  rcases clear7 ap oa vp v e hp oh dvd with h|h
  · omega
  have pa : 0<A := by omega
  have b : (A+8)^15 < 2^60*V := by
    apply lt_of_mul_lt_mul_left _ (show 0≤A+8 by omega)
    linarith only [pow_lt_pow_left₀ height (by positivity) (by decide : 2≠0),low]
  have r : A^2 < (2^34*H)^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0≤A^13 by positivity)
    linarith only [pow_le_pow_left₀ pa.le (show A≤A+8 by omega) 15,b,h]
  exact lt_of_not_ge fun c => r.not_ge (pow_le_pow_left₀ (by positivity) c 2)

#print axioms linear7
#print axioms clear8
#print axioms clear9
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
