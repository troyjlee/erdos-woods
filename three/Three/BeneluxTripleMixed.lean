import Three.BeneluxMixedFourth

/-!
# Mixed fourth-power exclusions in a matching triple

The square family on either overlap forces the unpaired large entry
to be 2 modulo its partner. All its primes must then be 2, but a
square modulo four prevents divisibility by four.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Mixed

private theorem endpoint {a b k : ℕ} (hb : 2 < b)
    (same : a.primeFactors = b.primeFactors)
    (eq : b = a*k + 2) (h4 : ¬ 4 ∣ b) : False := by
  have h : b = 2 ^ b.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    have ha := Nat.dvd_of_mem_primeFactors (same.symm.subset
      (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    rw [eq] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha k)).mpr hd)
  have high : 2 ≤ b.primeFactorsList.length := by
    by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b.primeFactorsList.length ≤ 1 by omega)
    omega
  exact h4 (h.symm ▸ (pow_dvd_pow 2 high))

private theorem square_residue (n : ℕ) : n^2 % 4 = n % 2 := by
  exact_mod_cast Int.sq_emod_four (n : ℤ)

/-- At every position dividing its partner, neither adjacent column
can have all prime exponents bounded by four times their old values. -/
theorem triple {x y : ℕ} (hx : 0 < x) (lt : x < y)
    (h₀ : x.primeFactors = y.primeFactors)
    (h₁ : (x+1).primeFactors = (y+1).primeFactors)
    (h₂ : (x+2).primeFactors = (y+2).primeFactors) :
    (x ∣ y → ¬ (y+1 ∣ (x+1)^4)) ∧
    (x+1 ∣ y+1 → ¬ (y ∣ x^4) ∧ ¬ (y+2 ∣ (x+2)^4)) ∧
    (x+2 ∣ y+2 → ¬ (y+1 ∣ (x+1)^4)) := by
  have left : ¬ ((x ∣ y ∧ y+1 ∣ (x+1)^4) ∨ (x+1 ∣ y+1 ∧ y ∣ x^4)) := by
    intro hit
    have sq := (fourth hx lt h₀ h₁ hit).1
    have mod := square_residue (x+1)
    exact endpoint (by omega) h₂ (k:=x) (by nlinarith only [sq]) (by omega)
  have right : ¬ ((x+1 ∣ y+1 ∧ y+2 ∣ (x+2)^4) ∨
      (x+2 ∣ y+2 ∧ y+1 ∣ (x+1)^4)) := by
    intro hit
    have sq : y+2 = (x+2)^2 := (fourth (Nat.succ_pos x) (Nat.succ_lt_succ lt) h₁ h₂ hit).1
    have mod := square_residue (x+2)
    have eq : y = x*(x+4)+2 := by nlinarith only [sq]
    exact endpoint (by nlinarith [Nat.mul_pos hx (by omega : 0 < x+4)]) h₀ eq (by omega)
  exact ⟨fun d h => left (.inl ⟨d,h⟩),
    fun d => ⟨fun h => left (.inr ⟨d,h⟩), fun h => right (.inl ⟨d,h⟩)⟩,
    fun d h => right (.inr ⟨d,h⟩)⟩

#print axioms triple
end ErdosWoods.Three.Benelux.Mixed
