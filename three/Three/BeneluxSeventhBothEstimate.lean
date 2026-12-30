import Three.BeneluxSeventhBothReduction
import Three.BeneluxSeventhPlusExclude

/-! # The two offset ranges and the exclusion for small gcd -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both

theorem precise {A : ℤ} (ap : 65537≤A) :
    0<polynomial A+2*2162125 ∧
    (polynomial A+2*2162125)^2 < A^14+16*A^13-512*A^7 ∧
    A^14+16*A^13+512*A^7 < (polynomial A+2*2162820)^2 := by
  let q := A-65537
  have qp : 0≤q := by unfold q;omega
  unfold polynomial
  rw [show A=q+65537 by unfold q;ring]
  refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

theorem rational_bounds {A u k : ℤ} (ap : 129≤A)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k)
    (pos : 0≤polynomial A+2*u) (lim : |k|≤2900*A^7) :
    2156200 ≤ u+28114944/(A+13) ∧ u+28114944/(A+13) ≤ 2169400 := by
  obtain ⟨fp,lo,hi⟩ := bounds ap
  obtain ⟨l,r⟩ := abs_le.mp lim
  have p : 0<A := by omega
  have dp : 0<A+13 := by omega
  have n := Int.emod_nonneg 28114944 dp.ne'
  have w := Int.emod_lt_of_pos 28114944 dp
  have b := Int.emod_add_mul_ediv 28114944 (A+13)
  have lower : A^14+16*A^13-23200*A^7 ≤ (polynomial A+2*u)^2 := by
    linarith only [eq,r]
  have upper : (polynomial A+2*u)^2 ≤ A^14+16*A^13+23200*A^7 := by
    linarith only [eq,l]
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

theorem precise_bounds {A u k : ℤ} (ap : 65537≤A)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k)
    (pos : 0≤polynomial A+2*u) (lim : |k|≤64*A^7) :
    2162125≤u ∧ u≤2162820 := by
  obtain ⟨fp,lo,hi⟩ := precise ap
  obtain ⟨l,r⟩ := abs_le.mp lim
  have p : 0<A := by omega
  constructor
  · by_contra! neg
    have b := pow_le_pow_left₀ pos (show polynomial A+2*u≤polynomial A+2*2162125 by omega) 2
    linarith only [eq,r,lo,b]
  by_contra! neg
  have b := pow_le_pow_left₀ (by omega : 0≤polynomial A+2*2162820)
    (show polynomial A+2*2162820≤polynomial A+2*u by omega) 2
  linarith only [eq,l,hi,b]


theorem offset {A z k : ℤ} (ap : 129≤A) (res : A%8=1) (sm : k^2<2^28*A^13)
    (eq : z^2=A^14+16*A^13-8*k) :
    ∃ u : ℤ, 2156200 ≤ u+28114944/(A+13) ∧ u+28114944/(A+13) ≤ 2169400 ∧
      (65537≤A → 2162125≤u ∧ u≤2162820) ∧
      (polynomial A+2*u)^2=A^14+16*A^13-8*k ∧ 0≤polynomial A+2*u := by
  have a : A%2=1 := by omega
  have p (n : ℕ) : A^n%2=1 := by
    induction n with
    | zero => rw [pow_zero];decide
    | succ n ih => rw [pow_succ,Int.mul_emod,a,ih];decide
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq];have := p 14;omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  obtain ⟨u,h⟩ : (2:ℤ) ∣ |z|-polynomial A := by unfold polynomial;have := p 7;omega
  have e : |z|=polynomial A+2*u := by omega
  have h : (polynomial A+2*u)^2=A^14+16*A^13-8*k := by rw [←e,sq_abs,eq]
  have pos : 0≤polynomial A+2*u := by rw [←e];exact abs_nonneg _
  have lim (c : ℤ) (cp : 0<c) (big : 2^28≤c^2*A) : |k|≤c*A^7 := by
    have pa : 0<A := by omega
    by_contra! bad
    have u := pow_le_pow_left₀ (by positivity) bad.le 2
    rw [sq_abs] at u
    linarith only [sm,u,mul_le_mul_of_nonneg_right big (show 0≤A^13 by positivity)]
  obtain ⟨l,r⟩ := rational_bounds ap h pos (lim _ (by decide) (by omega))
  exact ⟨u,l,r,fun large => precise_bounds large h pos (lim _ (by decide) (by omega)),h,pos⟩

theorem tiny {A u k h : ℤ} (ap : 129≤A) (res : A%8=1)
    (hp : 0≤h) (b : 8*h≤A) (cost : |k|≤h^7) (dvd : k∣A^14)
    (par : u%4=1 ∨ u%4=2) (pos : 0≤polynomial A+2*u)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k) : False := by
  have lim : 8^7 * |k| ≤ A^7 := by
    linarith only [pow_le_pow_left₀ (by omega : 0≤8*h) b 7,cost]
  by_cases big : 16777216≤A
  · have poly :
        0<polynomial A+2*2162686 ∧
        8^6*(polynomial A+2*2162686)^2 < 8^6*(A^14+16*A^13)-A^7 ∧
        8^6*(A^14+16*A^13)+A^7 < 8^6*(polynomial A+2*2162689)^2 := by
      let q := A-16777216
      have qp : 0≤q := by unfold q;omega
      unfold polynomial
      rw [show A=q+16777216 by unfold q;ring]
      refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity
    obtain ⟨a,l,r⟩ := poly
    rcases (show u≤2162686 ∨ 2162689≤u by omega) with bad|bad
    · linarith only [l,eq,lim,le_abs_self k,
        pow_le_pow_left₀ pos (show polynomial A+2*u≤polynomial A+2*2162686 by omega) 2]
    linarith only [r,eq,lim,neg_le_abs k,
        pow_le_pow_left₀ (by omega : 0≤polynomial A+2*2162689)
          (show polynomial A+2*2162689≤polynomial A+2*u by omega) 2]
  apply Plus.excludes ap res _ dvd eq
  have p := pow_le_pow_left₀ (by positivity) lim 2
  rw [mul_pow,sq_abs] at p
  have pa : 0<A := by omega
  have q := pow_le_pow_left₀ pa.le (le_of_not_ge big) 3
  linarith only [p,mul_le_mul_of_nonneg_right q (show 0≤A^11 by positivity),pow_pos pa 11]

#print axioms offset
#print axioms tiny
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
