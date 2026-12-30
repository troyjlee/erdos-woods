import Three.BeneluxSixthReduction

/-! # The same two offset intervals also suffice at exponent 23 -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Sixth

private theorem offset23 {A z k : ℤ} (res : A%8=1)
    (eq : z^2=A^12+16*A^11-8*k) :
    ∃ u : ℤ, |z|=polynomial A-2*u := by
  have a : A%2=1 := by omega
  have p (n : ℕ) : A^n%2=1 := by
    induction n with
    | zero => rw [pow_zero];decide
    | succ n ih => rw [pow_succ,Int.mul_emod,a,ih];decide
  have even : (|z|^2)%2=1 := by rw [sq_abs,eq];have := p 12;omega
  have odd : |z|%2=1 := by
    rw [sq,Int.mul_emod] at even
    by_contra h
    rw [show |z|%2=0 by omega] at even
    contradiction
  obtain ⟨u,e⟩ : (2:ℤ)∣polynomial A-|z| := by unfold polynomial;have := p 6;omega
  have he : |z|=polynomial A-2*u := by omega
  exact ⟨u,he⟩

theorem offset_bounds {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤580*A^6) (sharp : 16385≤A → |k|≤72*A^6)
    (eq : z^2=A^12+16*A^11-8*k) :
    ∃ u : ℤ, 154000≤u ∧ u≤173400 ∧ (16385≤A → 171730≤u ∧ u≤172190) ∧
      0≤polynomial A-2*u ∧ (polynomial A-2*u)^2=A^12+16*A^11-8*k := by
  obtain ⟨fp,lo,hi⟩ := bounds ap
  obtain ⟨l,u⟩ := abs_le.mp lim
  obtain ⟨m,h⟩ := offset23 res eq
  have lower : m≤173400 := by
    by_contra! bad
    have f := pow_le_pow_left₀ (abs_nonneg z) (show |z|≤polynomial A-346800 by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,lo,u]
  have upper : 154000≤m := by
    by_contra! bad
    have f := pow_le_pow_left₀ (by omega : 0≤polynomial A-308000)
      (show polynomial A-308000≤|z| by omega) 2
    rw [sq_abs] at f
    linarith only [eq,f,hi,l]
  have tight (large : 16385≤A) : 171730≤m ∧ m≤172190 := by
    obtain ⟨fp,lo,hi⟩ := precise large
    obtain ⟨l,u⟩ := abs_le.mp (sharp large)
    have lower : m≤172190 := by
      by_contra! bad
      have f := pow_le_pow_left₀ (abs_nonneg z) (show |z|≤polynomial A-344380 by omega) 2
      rw [sq_abs] at f
      linarith only [eq,f,lo,u]
    have upper : 171730≤m := by
      by_contra! bad
      have f := pow_le_pow_left₀ (by omega : 0≤polynomial A-343460)
        (show polynomial A-343460≤|z| by omega) 2
      rw [sq_abs] at f
      linarith only [eq,f,hi,l]
    exact ⟨upper,lower⟩
  exact ⟨m,upper,lower,tight,by rw [←h];exact abs_nonneg z,by rw [←h,sq_abs,eq]⟩

#print axioms offset_bounds
end ErdosWoods.Three.Benelux.Dividing.Nine.Sixth
