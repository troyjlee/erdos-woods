import Three.BeneluxDependent
import Three.BeneluxDivisible
import Mathlib.Tactic.Linarith

/-!
# Large valuation ratios in divisible pairs

If both entries divide their partners and the gap is not the product
of the smaller entries, each column contains a prime with substantial
growth. For the second column the key observation is that a factorization
of `(a+1)^3` into two factors congruent to 1 modulo a cannot have
both factors strictly larger than a+1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Divisible

/-- The only multiple of U that can equal a² is U itself. -/
private theorem first_factor {a D : ℕ} (ha : 0 < a) (hd : 0 < D)
    (div : U a D ∣ a^2) : U a D = a^2 := by
  obtain ⟨w, hw⟩ := div
  have large : a < U a D := by
    unfold U
    have := Nat.mul_le_mul_left (a+1) hd
    omega
  have small : w < a+1 := by
    by_contra! h
    have := Nat.mul_le_mul (le_of_lt large) h
    nlinarith
  have hsq : a^2 ≡ 1 [MOD a+1] := by
    change a^2 % (a+1) = 1 % (a+1)
    rw [← Nat.add_mod_right (a^2), show a^2+(a+1) = 1+(a+1)*a by ring,
      Nat.add_mul_mod_self_left]
  have hu : U a D ≡ 1 [MOD a+1] := Nat.add_mul_mod_self_left _ _ _
  have e := (hu.mul_right w).symm.trans (hw ▸ hsq)
  rw [one_mul] at e
  rw [e.eq_of_lt_of_lt small (by omega),mul_one] at hw
  exact hw.symm

/-- If two factors of (a+1)³ are each 1 modulo a and one is
larger than a+1, the other must equal 1 or a+1. -/
private theorem cubic {a D k : ℕ} (ha : 0 < a) (hd : 1 < D)
    (eq : (a+1)^3 = (1+a*D)*(1+a*k)) : k ≤ 1 := by
  by_contra! hk
  have h : D+k + a*(D*k) = 3 + a*(a+3) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    nlinarith only [eq]
  have ge : a+3 ≤ D+k := by
    have dv : a ∣ D+k-3 := by
      apply (Nat.modEq_iff_dvd' (by omega : 3 ≤ D+k)).mp
      change 3 % a = (D+k) % a
      rw [← Nat.add_mul_mod_self_left 3 a (a+3), ← h, Nat.add_mul_mod_self_left]
    have := Nat.le_of_dvd (by omega : 0 < D+k-3) dv
    omega
  have hdk : 2*a+2 ≤ D*k := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ D by omega)
    subst D
    nlinarith only [ge,Nat.mul_le_mul_left n hk]
  nlinarith only [h,ge,Nat.mul_le_mul_left a hdk,Nat.mul_pos ha ha]

private theorem second_factor {a D : ℕ} (ha : 0 < a) (hd : 1 < D)
    (div : V a D ∣ (a+1)^3) : V a D = (a+1)^2 ∨ V a D = (a+1)^3 := by
  obtain ⟨w,hw⟩ := div
  have pos : 0 < w := Nat.pos_of_dvd_of_pos
    (dvd_trans (dvd_mul_left _ _) hw.symm.dvd) (by positivity : 0 < (a+1)^3)
  have hpow : (a+1)^3 ≡ 1 [MOD a] := by
    have h : a+1 ≡ 1 [MOD a] := Nat.add_mod_left _ _
    simpa only [one_pow] using h.pow 3
  have hv : V a D ≡ 1 [MOD a] := Nat.add_mul_mod_self_left _ _ _
  have e := (hv.mul_right w).symm.trans (hw ▸ hpow)
  rw [one_mul] at e
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' pos).mp e.symm
  have ew : w = 1+a*k := by omega
  rw [ew] at hw
  have low := cubic ha hd hw
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact Or.inr (by simpa only [mul_zero,add_zero,mul_one] using hw.symm)
  · left
    apply Nat.eq_of_mul_eq_mul_right (show 0 < a+1 by omega)
    rw [mul_one,add_comm 1 a] at hw
    exact hw.symm.trans (pow_succ _ 2)

/-- In the divisible case, either of these upper exponent bounds
forces the classified square family. -/
theorem power_cap {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (d₀ : a ∣ b) (d₁ : a+1 ∣ b+1)
    (cap : b ∣ a^3 ∨ b+1 ∣ (a+1)^4) :
    b+1 = (a+1)^2 ∧ fresh a b = 1 := by
  obtain ⟨hd,hb,hb',_⟩ := coordinates lt d₀ d₁
  by_cases eq : index a b = 1
  · have sq : b+1 = (a+1)^2 := by rw [hb',eq]; unfold V; ring
    exact ⟨sq,Dependent.fresh_one lt sq⟩
  obtain ⟨i,m,hi,he⟩ : ∃ i m : ℕ, i < 2 ∧ (a+i)^m = (b+i)^1 := by
    rcases cap with h | h
    · rw [hb, pow_succ' a 2] at h
      have u := first_factor ha hd (Nat.dvd_of_mul_dvd_mul_left ha h)
      exact ⟨0,3,by decide,by rw [add_zero,add_zero,pow_one,hb,u,pow_succ']⟩
    · rw [hb', pow_succ' (a+1) 3] at h
      rcases second_factor ha (lt_of_le_of_ne hd (Ne.symm eq))
          (Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos a) h) with v | v
      · exact ⟨1,3,by decide,by rw [pow_one,hb',v,pow_succ']⟩
      · exact ⟨1,4,by decide,by rw [pow_one,hb',v,pow_succ']⟩
  have hit := dependent_classification ha lt left.symm.subset right.symm.subset hi
    (.inr (by decide)) he
  exact ⟨hit.1,hit.2.2⟩

private theorem prime_growth {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (same : a.primeFactors = b.primeFactors) (bad : ¬ b ∣ a^k) :
    ∃ p ∈ a.primeFactors, k*a.factorization p < b.factorization p := by
  by_contra! no
  apply bad
  rw [← Nat.factorization_le_iff_dvd hb.ne' (Nat.pow_pos ha).ne', Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases h : p ∈ a.primeFactors
  · exact no p h
  rw [same,← Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h
  rw [h]
  exact Nat.zero_le _

/-- Both columns have large valuation ratios if the normalized gap
is larger than one. The witnessing primes are necessarily distinct. -/
theorem two_large_ratios {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (d₀ : a ∣ b) (d₁ : a+1 ∣ b+1) (big : 1 < index a b) :
    (∃ p ∈ a.primeFactors, 3*a.factorization p < b.factorization p) ∧
    (∃ q ∈ (a+1).primeFactors, 4*(a+1).factorization q < (b+1).factorization q) := by
  have bad : ¬ (b ∣ a^3 ∨ b+1 ∣ (a+1)^4) := by
    intro cap
    have sq := (power_cap ha lt left right d₀ d₁ cap).1
    have gap := (Dependent.square_gap sq).2
    unfold index at big
    rw [gap,Nat.div_self (by positivity : 0 < a*(a+1))] at big
    omega
  exact ⟨prime_growth ha (by omega) left (fun h => bad (.inl h)),
    prime_growth (by omega) (by omega) right (fun h => bad (.inr h))⟩

#print axioms power_cap
#print axioms two_large_ratios

end ErdosWoods.Three.Benelux.Divisible
