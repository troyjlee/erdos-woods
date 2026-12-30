import Three.BeneluxEndsNarrow
import Three.BeneluxEvenRank
import Three.BeneluxLiftSound
import Three.BeneluxRecipCentre

/-! # One endpoint must have a prime exponent ratio greater than nine -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem no_endpoint_ninths {x y : ℕ} (lt : x<y) (hi : 2^56<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y∣x^9 ∧ y+2∣(x+2)^9) := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have large := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  have det : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have u : 2*x^8=(2+s*(x+1)*(x+2))*a := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [ha,congrArg (fun k => k*a) det]
  have w : 2*(x+2)^8=(2+s*(x+1)*x)*b := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [hb,congrArg (fun k => k*b) det]
  have ev : (2:ℤ) ∣ (s:ℤ)*(((x:ℤ)+1)^2-1) := by
    obtain ⟨V,hV⟩ := m
    have d : 2*(y+1)=2*(x+1)+(x+1)*(s*x*(x+2)) := by linarith only [det]
    rw [hV] at d
    have t : 2*V=2+s*x*(x+2) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
      linarith only [d]
    have t' : 2*(V:ℤ)=2+(s:ℤ)*x*((x:ℤ)+2) := by exact_mod_cast t
    exact ⟨(V:ℤ)-1,by linarith only [t']⟩
  have big : (s:ℤ)≤300000 → 7000≤(x:ℤ)+1 := by
    intro small
    by_contra! bad
    have small' : s≤300000 := by omega
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show x≤7000 by omega) (show x+1≤7000 by omega)) (show x+2≤7001 by omega)) small'
    omega
  apply Dividing.Ends.Ninth.no_pair (X:=(x:ℤ)+1) (s:=s) (by omega) (by omega) ev big
  rw [show (x:ℤ)+1+1=x+2 by ring,show (x:ℤ)+1-1=x by ring]
  exact ⟨⟨a,by exact_mod_cast u⟩,⟨b,by exact_mod_cast w⟩⟩

theorem endpoint_jump_nine {x y : ℕ} (lt : x<y) (hi : 2^56<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ i : ℕ, (i=0 ∨ i=2) ∧ ∃ p : ℕ, p.Prime ∧ p∣x+i ∧
      9*(x+i).factorization p < (y+i).factorization p := by
  have pos : 0<x := by
    have l : x∣y := div 0 (by decide)
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  by_cases a : y∣x^9
  · have b := fun h => no_endpoint_ninths lt hi same div ⟨a,h⟩
    exact ⟨2,.inr rfl,high_factor (by omega) (by omega) (same 2 (by decide)) b⟩
  exact ⟨0,.inl rfl,high_factor pos (by omega) (same 0 (by decide)) a⟩

#print axioms no_endpoint_ninths
#print axioms endpoint_jump_nine
end ErdosWoods.Three.Benelux.Shared
