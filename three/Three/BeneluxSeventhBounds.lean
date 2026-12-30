import Three.BeneluxSeventhCheck

/-!
# A rational correction to the seventh-degree approximation

The last constant term in the square root is 4325376. Rather than use
that term alone we subtract 56229888/(A+13), so that the remaining
error stays small even for A near 129. All comparisons are polynomial
inequalities after clearing the positive denominator.
-/

set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh

theorem bounds {A : ℤ} (ap : 129≤A) :
    0<(A+13)*(polynomial A+2*2156200)-2*28114944 ∧
    ((A+13)*(polynomial A+2*2156200)-2*28114944)^2 <
      (A+13)^2*(A^14+16*A^13-23200*A^7) ∧
    (A+13)^2*(A^14+16*A^13+23200*A^7) <
      ((A+13)*(polynomial A+2*2169400)-2*28114944)^2 := by
  let q := A-129
  have qp : 0≤q := by unfold q;omega
  unfold polynomial
  rw [show A=q+129 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem precise {A : ℤ} (ap : 32769≤A) :
    0<polynomial A+2*2161450 ∧
    (polynomial A+2*2161450)^2 < A^14+16*A^13-1456*A^7 ∧
    A^14+16*A^13+1456*A^7 < (polynomial A+2*2163060)^2 := by
  let q := A-32769
  have qp : 0≤q := by unfold q;omega
  unfold polynomial
  rw [show A=q+32769 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem rational_bounds {A u k : ℤ} (ap : 129≤A)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k*A)
    (pos : 0≤polynomial A+2*u) (lim : |k|≤2900*A^6) :
    2156200 ≤ u+28114944/(A+13) ∧ u+28114944/(A+13) ≤ 2169400 := by
  obtain ⟨fp,lo,hi⟩ := bounds ap
  obtain ⟨l,r⟩ := abs_le.mp lim
  have p : 0<A := by omega
  have dp : 0<A+13 := by omega
  have n := Int.emod_nonneg 28114944 dp.ne'
  have w := Int.emod_lt_of_pos 28114944 dp
  have b := Int.emod_add_mul_ediv 28114944 (A+13)
  have lower : A^14+16*A^13-23200*A^7 ≤ (polynomial A+2*u)^2 := by
    linarith only [eq,mul_le_mul_of_nonneg_right r p.le]
  have upper : (polynomial A+2*u)^2 ≤ A^14+16*A^13+23200*A^7 := by
    linarith only [eq,mul_le_mul_of_nonneg_right l p.le]
  constructor
  · by_contra! neg
    have a : (A+13)*(polynomial A+2*u) ≤ (A+13)*(polynomial A+2*2156200)-2*28114944 := by
      have v := mul_le_mul_of_nonneg_left
        (show u+28114944/(A+13)≤2156199 by omega) dp.le
      linarith only [v,b,w]
    have c := pow_le_pow_left₀ (mul_nonneg dp.le pos) a 2
    rw [mul_pow] at c
    exact lo.not_ge ((mul_le_mul_of_nonneg_left lower (sq_nonneg (A+13))).trans c)
  by_contra! neg
  have a : (A+13)*(polynomial A+2*2169400)-2*28114944 ≤ (A+13)*(polynomial A+2*u) := by
    have v := mul_le_mul_of_nonneg_left
      (show 2169400≤u+28114944/(A+13) by omega) dp.le
    linarith only [v,b,n]
  have fp' : 0≤(A+13)*(polynomial A+2*2169400)-2*28114944 := by linarith only [dp,fp]
  have c := pow_le_pow_left₀ fp' a 2
  rw [mul_pow] at c
  exact hi.not_ge (c.trans (mul_le_mul_of_nonneg_left upper (sq_nonneg (A+13))))

theorem precise_bounds {A u k : ℤ} (ap : 32769≤A)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k*A)
    (pos : 0≤polynomial A+2*u) (lim : |k|≤182*A^6) :
    2161450≤u ∧ u≤2163060 := by
  obtain ⟨fp,lo,hi⟩ := precise ap
  obtain ⟨l,r⟩ := abs_le.mp lim
  have p : 0<A := by omega
  constructor
  · by_contra! neg
    have b := pow_le_pow_left₀ pos (show polynomial A+2*u≤polynomial A+2*2161450 by omega) 2
    linarith only [eq,mul_le_mul_of_nonneg_right r p.le,lo,b]
  by_contra! neg
  have b := pow_le_pow_left₀ (by omega : 0≤polynomial A+2*2163060)
    (show polynomial A+2*2163060≤polynomial A+2*u by omega) 2
  linarith only [eq,mul_le_mul_of_nonneg_right l p.le,hi,b]

#print axioms rational_bounds
#print axioms precise_bounds
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
