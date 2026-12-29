import Three.BeneluxScore

/-!
# Outward score comparisons at a dividing column

When a column divides exactly, the score of an endpoint two places
away can exceed it only if that endpoint also divides exactly.
The two weights switch their relative order between 10 and 11.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

/-- A proper divisor of s is at most s/2. Even doubled fourth powers
cannot compensate for this loss when 3s ≤ 5a. -/
private theorem force {a b s t : ℕ} (hs : 0 < s) (near : 3*s ≤ 5*a)
    (dvd : a ∣ b) (bad : score a b < score s t) : s ∣ t := by
  have l : a^4 ≤ score a b := by
    unfold score weight
    rw [Nat.gcd_eq_left dvd]
    exact Nat.le_mul_of_pos_left _ (by split <;> decide)
  have r : score s t ≤ 2 * (s.gcd t)^4 := by
    unfold score weight
    exact Nat.mul_le_mul_right _ (by split <;> decide)
  have big := lt_of_le_of_lt l (lt_of_lt_of_le bad r)
  apply Nat.gcd_eq_left_iff_dvd.mp
  symm
  apply Nat.eq_of_dvd_of_lt_two_mul hs.ne' (Nat.gcd_dvd_left _ _)
  by_contra! h
  have step := Nat.pow_le_pow_left (show 6 * s.gcd t ≤ 5 * a by omega) 4
  rw [mul_pow,mul_pow] at step
  omega

private theorem switch (a : ℕ) :
    (a ≤ 10 ∧ 2*a^4 < (a+2)^4) ∨ (11 ≤ a ∧ (a+2)^4 < 2*a^4) := by
  by_cases e : a ≤ 10
  · left
    refine ⟨e,?_⟩
    have step := Nat.pow_le_pow_left (show 12*a ≤ 10*(a+2) by omega) 4
    rw [mul_pow,mul_pow] at step
    have p : 0 < (a+2)^4 := by positivity
    omega
  right
  refine ⟨by omega,?_⟩
  have step := Nat.pow_le_pow_left (show 11*(a+2) ≤ 13*a by omega) 4
  rw [mul_pow,mul_pow] at step
  have p : 0 < (a+2)^4 := by positivity
  omega

/-- There is no exception at a=2, since a doubled weight at b+2
already gives divisibility by 4. -/
theorem score_up_iff {a b : ℕ} (ha : 1 < a) (dvd : a ∣ b) :
    score a b < score (a+2) (b+2) ↔ a+2 ∣ b+2 ∧ (4 ∣ b → a ≤ 10) := by
  have full (bad : score a b < score (a+2) (b+2)) : a+2 ∣ b+2 := by
    by_cases h : 3 ≤ a
    · exact force (by omega) (by omega) dvd bad
    have e : a = 2 := by omega
    subst a
    by_contra miss
    have small : (2+2:ℕ).gcd (b+2) ≤ 2 := by
      by_contra! big
      exact miss (Nat.gcd_eq_left_iff_dvd.mp
        (Nat.eq_of_dvd_of_lt_two_mul (by decide : 2 + 2 ≠ 0) (Nat.gcd_dvd_left _ _) (by omega)).symm)
    have f := Nat.pow_le_pow_left small 4
    unfold score weight at bad
    rw [Nat.gcd_eq_left dvd,ite_eq_right miss] at bad
    split at bad <;> omega
  constructor
  · intro bad
    refine ⟨full bad,?_⟩
    have d := full bad
    intro h
    unfold score weight at bad
    rw [Nat.gcd_eq_left dvd,Nat.gcd_eq_left d,ite_eq_left h,
      ite_eq_right (by omega : ¬ 4 ∣ b+2)] at bad
    rcases switch a with s|s <;> omega
  · rintro ⟨d,h⟩
    unfold score weight
    rw [Nat.gcd_eq_left dvd,Nat.gcd_eq_left d]
    have lt := Nat.pow_lt_pow_left (show a < a+2 by omega) (by decide : 4 ≠ 0)
    rcases switch a with s|s <;> split_ifs <;> omega

/-- With no parity hypothesis the sharp minimum of the starting value
for a downward failure is 12. -/
theorem score_down_iff {a b : ℕ} (ha : 1 < a) (lt : a < b) (dvd : a+1 ∣ b+1) :
    score (a+1) (b+1) < score (a-1) (b-1) ↔
      a-1 ∣ b-1 ∧ 4 ∣ b-1 ∧ 12 ≤ a := by
  have step := Nat.pow_lt_pow_left (show a-1 < a+1 by omega) (by decide : 4 ≠ 0)
  have edge := switch (a-1)
  rw [show a-1+2 = a+1 by omega] at edge
  constructor
  · intro bad
    have d : a-1 ∣ b-1 := force (by omega) (by omega) dvd bad
    refine ⟨d,?_⟩
    unfold score weight at bad
    rw [Nat.gcd_eq_left dvd,Nat.gcd_eq_left d] at bad
    split_ifs at bad <;> omega
  · rintro ⟨d,h,high⟩
    unfold score weight
    rw [Nat.gcd_eq_left dvd,Nat.gcd_eq_left d,ite_eq_left h,
      ite_eq_right (by omega : ¬ 4 ∣ b+1)]
    omega

/-- With an even gap (in particular with matching prime supports),
both lower endpoints must be multiples of four. -/
theorem score_down_even_iff {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (even : 2 ∣ b-a) (dvd : a+1 ∣ b+1) :
    score (a+1) (b+1) < score (a-1) (b-1) ↔
      a-1 ∣ b-1 ∧ 4 ∣ a-1 ∧ 4 ∣ b-1 ∧ 13 ≤ a := by
  rw [score_down_iff ha lt dvd]
  have imp : 4 ∣ a+1 → 4 ∣ b+1 := fun h => h.trans dvd
  omega

#print axioms score_up_iff
#print axioms score_down_iff
#print axioms score_down_even_iff

/-- In a matching pair the upper failure cannot use a doubled left score.
Indeed the two possible starts 4 and 8 would give a fresh prime despite
the single-prime support in the first column. -/
theorem score_up_match_iff {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors) (dvd : a ∣ b) :
    score a b < score (a+2) (b+2) ↔ a+2 ∣ b+2 ∧ ¬4 ∣ b := by
  rw [score_up_iff ha dvd]
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun e => (h.2 e).elim⟩⟩
  intro four
  have two : 2 ∣ a := Nat.dvd_of_mem_primeFactors (left.symm.subset
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩))
  have imp : 4 ∣ a+2 → 4 ∣ b+2 := fun e => e.trans h.1
  have tiny := h.2 four
  have alt : a = 4 ∨ a = 8 := by omega
  have single : (a+0).primeFactors.card ≤ 1 := by
    rcases alt with rfl|rfl
    · rw [show 4+0=(2:ℕ)^2 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
      simp
    · rw [show 8+0=(2:ℕ)^3 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
      simp
  have none := single_prime_fresh (by omega) lt left right (by decide : 0 < 2) single
  have bad (p : ℕ) (pr : p.Prime) (miss : ¬p ∣ b) (next : ¬p ∣ b+1)
      (hit : p ∣ b-a) : False := by
    have e : p ∣ fresh a b := Finset.dvd_prod_of_mem id
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hit,by omega⟩,miss,next⟩)
    rw [none] at e
    exact pr.ne_one (Nat.eq_one_of_dvd_one e)
  rcases alt with rfl|rfl
  · have d : 3 ∣ b+2 := dvd_trans (by decide : 3 ∣ 4+2) h.1
    exact bad 3 (by decide) (by omega) (by omega) (by omega)
  · have d : 5 ∣ b+2 := dvd_trans (by decide : 5 ∣ 8+2) h.1
    exact bad 5 (by decide) (by omega) (by omega) (by omega)

/-- Sharp examples for the two lower thresholds, without support assumptions. -/
example : 12+1 ∣ 441+1 ∧ score (12+1) (441+1) < score (12-1) (441-1) := by decide
example : 6 ∣ 97-13 ∧ 13+1 ∣ 97+1 ∧ score (13+1) (97+1) < score (13-1) (97-1) := by decide

#print axioms score_up_match_iff
end ErdosWoods.Three.Benelux.Shared
