import Three.BeneluxTurnLimits
import Three.BeneluxSeventhBounds

/-! # Divisibility and parity of the constant term in the seventh-degree approximation -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh

private theorem residue {A u k : ℤ} (res : A%8=1) (dvd : k∣A^13)
    (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k*A) :
    u%4=1 ∨ u%4=2 := by
  have r : A^2 ≡ 1 [ZMOD 16] := by
    obtain ⟨a,h⟩ : (8:ℤ) ∣ A-1 := by omega
    rw [Int.modEq_iff_dvd]
    refine ⟨-a*(4*a+1),?_⟩
    rw [show A=1+8*a by omega];ring
  have t : A^14%16=1 := by
    have e := r.pow 7
    rw [←pow_mul,one_pow] at e
    exact e
  have ok : k%2=1 := by
    by_contra h
    have := dvd_trans (by omega : 2∣k) dvd
    have g := (show A ≡ 1 [ZMOD 8] from res).pow 13
    rw [one_pow] at g
    have w : A^13%8=1 := g
    omega
  have m : polynomial A%8=1 := by
    have a := (show A ≡ 1 [ZMOD 8] from res).pow 7
    rw [one_pow] at a
    have g : A^7%8=1 := a
    unfold polynomial
    omega
  have mod : (8*k*A)%16=8 := by
    have h : k*A%2=1 := by rw [Int.mul_emod,ok,show A%2=1 by omega];decide
    rw [mul_assoc];omega
  obtain ⟨c,hc⟩ : (8:ℤ)∣polynomial A-1 := by omega
  obtain ⟨w,hw⟩ : (4:ℤ)∣u-u%4 := by omega
  have p : ((1+2*(u%4))^2)%16=9 := by
    have s : (16:ℤ)∣(polynomial A+2*u)^2-(1+2*(u%4))^2 := by
      refine ⟨(c+w)*(1+2*(u%4)+4*(c+w)),?_⟩
      have e : polynomial A+2*u=1+2*(u%4)+8*(c+w) := by omega
      rw [e];ring
    omega
  by_contra! bad
  rcases (show u%4=0 ∨ u%4=3 by omega) with b|b <;> rw [b] at p <;> contradiction

private theorem offset {A z k : ℤ} (res : A%8=1)
    (eq : z^2=A^14+16*A^13-8*k*A) :
    ∃ u : ℤ, |z|=polynomial A+2*u ∧ A∣u^2 := by
  have a : A%2=1 := by omega
  have p (n : ℕ) : A^n%2=1 := by
    induction n with
    | zero => rw [pow_zero];decide
    | succ n ih => rw [pow_succ,Int.mul_emod,a,ih];decide
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq,mul_assoc 8];have := p 14;omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  obtain ⟨u,e⟩ : (2:ℤ)∣|z|-polynomial A := by unfold polynomial;have := p 7;omega
  have he : |z|=polynomial A+2*u := by omega
  refine ⟨u,he,?_⟩
  let b := A^6+8*A^5-32*A^4+256*A^3-2560*A^2+28672*A-344064
  have z0 : |z|=A*b+2*u := by rw [he];unfold polynomial b;ring
  have ds : A∣4*u^2 := by
    refine ⟨A^13+16*A^12-8*k-b*(A*b+4*u),?_⟩
    have t := (sq_abs z).trans eq
    rw [z0] at t
    linarith only [t]
  obtain ⟨j,r⟩ : (4:ℤ)∣A-1 := by omega
  convert dvd_sub (dvd_mul_right A (u^2)) (dvd_mul_of_dvd_right ds j) using 1
  linarith only [congrArg (fun q : ℤ => q*u^2) r]

theorem offset_bounds {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤2900*A^6) (sharp : 32769≤A → |k|≤182*A^6)
    (dvd : k∣A^13) (eq : z^2=A^14+16*A^13-8*k*A) :
    ∃ u : ℤ, |z|=polynomial A+2*u ∧ A∣u^2 ∧ (u%4=1 ∨ u%4=2) ∧
      2156200 ≤ u+28114944/(A+13) ∧ u+28114944/(A+13) ≤ 2169400 ∧
      (32769≤A → 2161450≤u ∧ u≤2163060) := by
  obtain ⟨u,h,d⟩ := offset res eq
  have p : 0≤polynomial A+2*u := by rw [←h];exact abs_nonneg z
  have e : (polynomial A+2*u)^2=A^14+16*A^13-8*k*A := by rw [←h,sq_abs,eq]
  obtain ⟨lo,hi⟩ := rational_bounds ap e p lim
  exact ⟨u,h,d,residue res dvd e,lo,hi,fun l => precise_bounds l e p (sharp l)⟩

#print axioms offset_bounds
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
