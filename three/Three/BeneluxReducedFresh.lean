import Three.BeneluxReducedCost

/-!
# A fresh-prime bound that retains unchanged primes and old gap factors

Only the primes of the two rising quotients are needed to bound the
full radical above the unused factors. In the reduced gap any power of
an old prime can be removed before charging the fresh product.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

private theorem cop_prod {s : Finset ℕ} {n : ℕ}
    (h : ∀ p ∈ s, p.Coprime n) : (∏ p ∈ s, p).Coprime n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul_left
      (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

/-- Remove any factor of D supported on the original two positions. -/
theorem strip {a b z k : ℕ} (dz : z ∣ gap a b)
    (old : z ∣ (b*(b+1))^k) : fresh a b * z ∣ gap a b := by
  have co : (fresh a b).Coprime (b*(b+1)) := by
    apply cop_prod
    intro p hp
    obtain ⟨mem,h₀,h₁⟩ := Finset.mem_filter.mp hp
    have pr := (Nat.mem_primeFactors.mp mem).1
    exact (pr.coprime_iff_not_dvd.mpr h₀).mul_right (pr.coprime_iff_not_dvd.mpr h₁)
  exact ((co.pow_right k).of_dvd_right old).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_div_of_mul_dvd (gap_dvd a b)) dz

/-- Every prime outside the rising quotient is fully represented by
the unused gcd. This includes primes with unchanged valuations. -/
theorem passive {a b : ℕ} (hb : 0 < b) :
    rad b ∣ unused a b * rad (high a b) := by
  have pos : 0 < high a b := Nat.pos_of_mul_pos_left
    ((high_mul a b).symm ▸ hb : 0 < a.gcd b * high a b)
  have h : b.primeFactors ⊆ (unused a b * rad (high a b)).primeFactors := by
    intro p hp
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have u := Nat.pos_of_dvd_of_pos (unused_dvd a b) (Nat.gcd_pos_of_pos_right _ hb)
    have r : 0 < rad (high a b) := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) pos
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,(Nat.mul_pos u r).ne'⟩
    have one : p ∣ high a b → p ∣ rad (high a b) := fun d =>
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨pr,d,pos.ne'⟩)
    rw [← high_mul a b] at pd
    rcases pr.dvd_mul.mp pd with d|d
    · rw [← split a b] at d
      rcases pr.dvd_mul.mp d with hit|hit
      · exact dvd_mul_of_dvd_right (one (hit.trans (Nat.gcd_dvd_left _ _))) _
      · exact dvd_mul_of_dvd_left hit _
    · exact dvd_mul_of_dvd_right (one d) _
  exact (Finset.prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd _)

/-- The simultaneous quadratic multiplier must pay a factor for every
prime which fails to rise, and two powers of every removed old factor. -/
theorem pressure {a b m z k : ℕ} (ha : 0 < a) (lt : a < b) (hm : 0 < m)
    (first : b ∣ m*a^2) (second : b+1 ∣ m*(a+1)^2)
    (dz : z ∣ gap a b) (old : z ∣ (b*(b+1))^k) :
    (fresh a b * z)^2 * (rad b * rad (b+1)) <
      m * (rad (high a b) * rad (high (a+1) (b+1))) := by
  have hb := ha.trans lt
  have pos (x y : ℕ) (hy : 0 < y) : 0 < rad (high x y) :=
    Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _)
      (Nat.pos_of_mul_pos_left ((high_mul x y).symm ▸ hy : 0 < x.gcd y * high x y))
  have ps (x y : ℕ) (hy : 0 < y) : rad y ≤ unused x y * rad (high x y) :=
    Nat.le_of_dvd (Nat.mul_pos
      (Nat.pos_of_dvd_of_pos (unused_dvd x y) (Nat.gcd_pos_of_pos_right _ hy)) (pos x y hy))
      (passive hy)
  have e := Nat.le_of_dvd (gap_pos lt) (strip dz old)
  calc (fresh a b * z)^2 * (rad b * rad (b+1)) ≤
         gap a b ^ 2 * ((unused a b * rad (high a b)) *
            (unused (a+1) (b+1) * rad (high (a+1) (b+1)))) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left e _) (Nat.mul_le_mul (ps a b hb) (ps (a+1) (b+1) (by omega)))
       _ = gap a b ^ 2 * (unused a b * unused (a+1) (b+1)) *
            (rad (high a b) * rad (high (a+1) (b+1))) := by ring
       _ < _ := Nat.mul_lt_mul_of_pos_right (cost ha lt hm first second)
          (Nat.mul_pos (pos a b hb) (pos (a+1) (b+1) (by omega)))

theorem sufficient {a b m z k : ℕ} (ha : 0 < a) (lt : a < b) (hm : 0 < m)
    (first : b ∣ m*a^2) (second : b+1 ∣ m*(a+1)^2)
    (dz : z ∣ gap a b) (old : z ∣ (b*(b+1))^k)
    (small : m * (rad (high a b) * rad (high (a+1) (b+1))) ≤
      (min (oddRad b) (oddRad (b+1)) * z)^2 * (rad b * rad (b+1))) :
    fresh a b < min (oddRad b) (oddRad (b+1)) := by
  have h := (pressure ha lt hm first second dz old).trans_le small
  exact Nat.lt_of_mul_lt_mul_right ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_right h))

#print axioms pressure
#print axioms sufficient
end ErdosWoods.Three.Benelux.Reduced
