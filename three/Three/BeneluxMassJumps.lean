import Three.BeneluxMassSeparation

/-! # Large-height jumps without a prescribed upper exponent -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000
namespace ErdosWoods.Three.Benelux.Shared

private theorem mass_nondvd {u v p a b : ℕ} (up : 0<u) (vp : 0<v)
    (lt : b*v.factorization p<a*u.factorization p) : ¬u^a∣v^b := by
  intro bad
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ up.ne') (pow_ne_zero _ vp.ne')).mpr bad p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul] at h
  exact lt.not_ge h

theorem center_jump_35 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (big : 2^268≤x+1) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 35*(x+1).factorization p < 4*(y+1).factorization p := by
  by_cases cap : y+1∣(x+1)^9
  · obtain ⟨p,_,hp,_,_,dp,_,high,_⟩ := center_separated_35 hx lt same l m r cap big
    exact ⟨p,hp,dp,high⟩
  obtain ⟨p,hp,dp,high⟩ := high_factor (by omega) (by omega) (same 1 (by decide)) cap
  exact ⟨p,hp,dp,by omega⟩

theorem no_center_35 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (big : 2^268≤x+1) :
    ¬(y+1)^4∣(x+1)^35 := by
  obtain ⟨_,_,_,high⟩ := center_jump_35 hx lt same l m r big
  exact mass_nondvd (by omega) (by omega) high

theorem center_low_5 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (big : 2^268≤x+1) : ¬(x+1)^5∣(y+1)^4 := by
  obtain ⟨_,_,_,_,_,_,_,_,low⟩ := center_separated_35 hx lt same l m r cap big
  exact mass_nondvd (by omega) (by omega) low

theorem center_jump_79 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (big : 2^5429≤x+1) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 79*(x+1).factorization p < 9*(y+1).factorization p := by
  by_cases cap : y+1∣(x+1)^9
  · obtain ⟨p,_,hp,_,_,dp,_,high,_⟩ := center_separated_79 hx lt same l m r cap big
    exact ⟨p,hp,dp,high⟩
  obtain ⟨p,hp,dp,high⟩ := high_factor (by omega) (by omega) (same 1 (by decide)) cap
  exact ⟨p,hp,dp,by omega⟩

theorem no_center_79 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (big : 2^5429≤x+1) :
    ¬(y+1)^9∣(x+1)^79 := by
  obtain ⟨_,_,_,high⟩ := center_jump_79 hx lt same l m r big
  exact mass_nondvd (by omega) (by omega) high

theorem center_low_11 {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (big : 2^5429≤x+1) : ¬(x+1)^11∣(y+1)^9 := by
  obtain ⟨_,_,_,_,_,_,_,_,low⟩ := center_separated_79 hx lt same l m r cap big
  exact mass_nondvd (by omega) (by omega) low

#print axioms center_jump_35
#print axioms no_center_35
#print axioms center_low_5
#print axioms center_jump_79
#print axioms no_center_79
#print axioms center_low_11
end ErdosWoods.Three.Benelux.Shared
