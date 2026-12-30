import Three.BeneluxValPrime

/-!
# Prime deficits in the two multiplier factors

Any multiplier with s² ≥ 16(x+1) has a deficient prime in at least
one of the two factors, including when both carry the prime three.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ErdosWoods.Three.Benelux.Shared.Val.Frame
variable {x y s U V W : ℕ} (F : Frame x y s U V W)
include F

theorem positive : 0 < loss s U V W ∧ 0 < endpoint s U V W ∧ 0 < center s V := by
  have lo := F.lower
  have h : 0 < loss s U V W * (endpoint s U V W * center s V) := by
    rw [loss_eq]
    exact Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
  have k := Nat.pos_of_mul_pos_left h
  exact ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_right k, Nat.pos_of_mul_pos_left k⟩

theorem endpoint_value (p : ℕ) :
    (endpoint s U V W).factorization p =
      min (5 * min ((s+1).factorization p) ((V-1).factorization p))
        ((U*W).factorization p) := by
  obtain ⟨up,vp,wp⟩ := F.quotients
  have g := Nat.gcd_pos_of_pos_left (V-1) (by omega : 0 < s+1)
  rw [endpoint,Nat.factorization_gcd (pow_ne_zero _ g.ne') (by positivity),
    Finsupp.inf_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_gcd (by omega) (by omega),Finsupp.inf_apply]

theorem balance (p : ℕ) :
    (loss s U V W).factorization p +
      ((endpoint s U V W).factorization p + (center s V).factorization p) =
        5*(s+1).factorization p + 3*(s-2).factorization p := by
  obtain ⟨a,b,c⟩ := F.positive
  have lo := F.lower
  have z := congrArg (fun n : ℕ => n.factorization p) (loss_eq s U V W)
  rw [Nat.factorization_mul a.ne' (by positivity),Nat.factorization_mul b.ne' c.ne',
      Nat.factorization_mul (by positivity) (pow_ne_zero _ (by omega)),
      Nat.factorization_pow,Nat.factorization_pow] at z
  simpa only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using z

theorem deficit {p : ℕ} (hp : p.Prime) (nt : p≠3) :
    (loss s U V W).factorization p =
      (5*(s+1).factorization p - (U*W).factorization p) +
      (3*(s-2).factorization p - V.factorization p) := by
  have a := F.balance p
  rw [F.prime_endpoint hp nt,F.prime_center] at a
  omega

theorem deficit_three :
    (loss s U V W).factorization 3 =
      (5*(s+1).factorization 3 - min (5*(V-1).factorization 3) ((U*W).factorization 3)) +
      (3*(s-2).factorization 3 - V.factorization 3) := by
  have a := F.balance 3
  rw [F.endpoint_value,F.prime_center] at a
  omega

theorem full (e : (s+1)^5 ∣ U*W) (k : (s-2)^3 ∣ V) :
    s^4 < 232*(x+1)^2 := by
  have lo := F.lower
  have nt : ¬3 ∣ (s+1)^5 := by
    intro h
    have z := Nat.prime_three.dvd_of_dvd_pow h
    have m : 3 ∣ V := (dvd_pow (by omega : 3 ∣ s-2) (by decide : 3≠0)).trans k
    exact (Nat.prime_three.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (h.trans e) F.coprime)) m
  have a := F.endpoint_five dvd_rfl e nt
  have b : endpoint s U V W ∣ (s+1)^5 :=
    (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 5)
  have z := F.bound
  rwa [loss,Nat.dvd_antisymm b a,center,Nat.gcd_eq_left k,
    Nat.div_self (by positivity),Nat.div_self (Nat.pow_pos (by omega)),one_mul,mul_one] at z

omit F in
private theorem power_test {a b n : ℕ} (ha : 0<a) (hb : 0<b)
    (test : ∀ p : ℕ, p.Prime → (n*a.factorization p) ≤ b.factorization p) :
    a^n ∣ b := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero n ha.ne') hb.ne').mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · exact test p hp
  simp [Nat.factorization_eq_zero_of_not_prime a hp]

/-- For a large multiplier the fifth endpoint powers or the third
central powers must fail at some prime. -/
theorem shortage (large : 16*(x+1) ≤ s^2) :
    ∃ p : ℕ, p.Prime ∧ ((U*W).factorization p < 5*(s+1).factorization p ∨
                          V.factorization p < 3*(s-2).factorization p) := by
  by_contra! h
  obtain ⟨up,vp,wp⟩ := F.quotients
  have lo := F.lower
  have m := F.full (power_test (by omega) (by positivity) (fun p hp => (h p hp).1))
    (power_test (by omega) (by omega) (fun p hp => (h p hp).2))
  nlinarith only [m,Nat.pow_le_pow_left large 2,sq_nonneg (x+1)]

end ErdosWoods.Three.Benelux.Shared.Val.Frame
