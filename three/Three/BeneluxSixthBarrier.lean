import Three.BeneluxSixthDivisors
import Three.BeneluxTurnLimits

/-! # A sixth-degree comparison excluding the twenty-first power -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

theorem bounds {A : ℤ} (ap : 129≤A) :
    0<polynomial A-346800 ∧ (polynomial A-346800)^2 < A^12+16*A^11-4640*A^6 ∧
    A^12+16*A^11+4640*A^6 < (polynomial A-308000)^2 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  unfold polynomial
  rw [show A=q+129 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem precise {A : ℤ} (ap : 16385≤A) :
    0<polynomial A-344380 ∧ (polynomial A-344380)^2 < A^12+16*A^11-576*A^6 ∧
    A^12+16*A^11+576*A^6 < (polynomial A-343460)^2 := by
  let q := A-16385
  have qp : 0≤q := by unfold q;omega
  unfold polynomial
  rw [show A=q+16385 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

private theorem offset {A z k : ℤ} (res : A%8=1)
    (eq : z^2=A^12+16*A^11-8*k*A) :
    ∃ u : ℤ, |z|=polynomial A-2*u ∧ A∣u^2 := by
  have a : A%2=1 := by omega
  have p (n : ℕ) : A^n%2=1 := by
    induction n with
    | zero => rw [pow_zero];decide
    | succ n ih => rw [pow_succ,Int.mul_emod,a,ih];decide
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq,mul_assoc 8];have := p 12;omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  obtain ⟨u,e⟩ : (2:ℤ)∣polynomial A-|z| := by unfold polynomial;have := p 6;omega
  have he : |z|=polynomial A-2*u := by omega
  refine ⟨u,he,?_⟩
  let b := A^5+8*A^4-32*A^3+256*A^2-2560*A+28672
  have z0 : |z|=A*b-2*u := by rw [he];unfold polynomial b;ring
  have ds : A∣4*u^2 := by
    refine ⟨A^11+16*A^10-8*k-b*(A*b-4*u),?_⟩
    have t := (sq_abs z).trans eq
    rw [z0] at t
    linarith only [t]
  obtain ⟨j,r⟩ : (4:ℤ)∣A-1 := by omega
  convert dvd_sub (dvd_mul_right A (u^2)) (dvd_mul_of_dvd_right ds j) using 1
  linarith only [congrArg (fun q : ℤ => q*u^2) r]

theorem near_square {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤580*A^5) (sharp : 16385≤A → |k|≤72*A^5)
    (dvd : k∣A^11) (eq : z^2=A^12+16*A^11-8*k*A) : False := by
  obtain ⟨fp,lo,hi⟩ := bounds ap
  obtain ⟨l,u⟩ := abs_le.mp lim
  obtain ⟨m,h,d⟩ := offset res eq
  have pos : 0<A := by omega
  have lower : m≤173400 := by
    by_contra! bad
    have f := pow_le_pow_left₀ (abs_nonneg z) (show |z|≤polynomial A-346800 by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,lo,mul_le_mul_of_nonneg_right u pos.le]
  have upper : 154000≤m := by
    by_contra! bad
    have f := pow_le_pow_left₀ (by omega : 0≤polynomial A-308000)
      (show polynomial A-308000≤|z| by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,hi,mul_le_mul_of_nonneg_right l pos.le]
  have tight (large : 16385≤A) : 171730≤m ∧ m≤172190 := by
    obtain ⟨fp,lo,hi⟩ := precise large
    obtain ⟨l,u⟩ := abs_le.mp (sharp large)
    have lower : m≤172190 := by
      by_contra! bad
      have f := pow_le_pow_left₀ (abs_nonneg z) (show |z|≤polynomial A-344380 by omega) 2
      rw [sq_abs] at f
      linarith only [eq,f,lo,mul_le_mul_of_nonneg_right u pos.le]
    have upper : 171730≤m := by
      by_contra! bad
      have f := pow_le_pow_left₀ (by omega : 0≤polynomial A-343460)
        (show polynomial A-343460≤|z| by omega) 2
      rw [sq_abs] at f
      linarith only [eq,f,hi,mul_le_mul_of_nonneg_right l pos.le]
    exact ⟨upper,lower⟩
  apply exclusion ap res upper lower tight d
  rw [←h,sq_abs,show A^12+16*A^11-z^2=8*(k*A) by linarith only [eq],pow_succ A 11]
  exact mul_dvd_mul_left 8 (mul_dvd_mul_right dvd A)

#print axioms near_square
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
