import Three.BeneluxOverlapEleven

/-!
# The twice-square column

If one column product is twice a square, every odd prime occurring
in either of the other two columns must split in ℚ(√2). In particular
the distinguished column carries the multiples of three. If it is the
middle one, both entries must be multiples of 120.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ErdosWoods.Three.Benelux.Overlap

variable {x y i : ℕ}

theorem same_div {j p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hj : j < 3) (hp : p.Prime) : p ∣ x+j ↔ p ∣ y+j :=
  ⟨fun f => Nat.dvd_of_mem_primeFactors ((same j hj).subset
    (Nat.mem_primeFactors.mpr ⟨hp,f,by omega⟩)),
   fun f => Nat.dvd_of_mem_primeFactors ((same j hj).symm.subset
    (Nat.mem_primeFactors.mpr ⟨hp,f,by omega⟩))⟩

/-- All odd primes occurring outside a twice-square column are
one or minus one modulo eight. -/
theorem split_two {b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hi : i < 3) (eq : b^2*2 = (x+i)*(y+i)) {j p : ℕ}
    (hj : j < 3) (ne : j ≠ i) (hp : p.Prime) (big : 2 < p)
    (hit : p ∣ x+j) : p%8 = 1 ∨ p%8 = 7 := by
  obtain ⟨t,h,_⟩ := residue hj hi ne hp big hit ((same_div hx hy same hj hp).mp hit) eq
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mp
  have q := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (show t.val^2 ≡ 2 [MOD p] from h)
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_two] at q
  exact ⟨_,q.symm⟩

theorem odd_residue {n : ℕ} (odd : n%2=1)
    (split : ∀ p : ℕ, p.Prime → 2 < p → p ∣ n → p%8=1 ∨ p%8=7) :
    n%8=1 ∨ n%8=7 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime p hp => exact split p hp (by have := hp.two_le; omega) (dvd_refl _)
  | mul a b ha hb =>
    have la : a%2=1 := by
      by_contra bad
      have := dvd_mul_of_dvd_left (by omega : 2 ∣ a) b
      omega
    have lb : b%2=1 := by
      by_contra bad
      have := dvd_mul_of_dvd_right (by omega : 2 ∣ b) a
      omega
    have f := ha la (fun p h g d => split p h g (dvd_mul_of_dvd_left d b))
    have t := hb lb (fun p h g d => split p h g (dvd_mul_of_dvd_right d a))
    rw [Nat.mul_mod]
    rcases f with f|f <;> rcases t with t|t <;> rw [f,t] <;> decide

theorem two_constraint {b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ k < 3, (x+k).primeFactors = (y+k).primeFactors)
    (hi : i < 3) (eq : b^2*2 = (x+i)*(y+i)) :
    6 ∣ x+i ∧ (i=1 → 120 ∣ x+i) ∧ (i≠1 → 16 ∣ x+i ∨ ¬4 ∣ x+i) := by
  have split := @split_two x y i b hx hy same hi eq
  have three (j : ℕ) (hj : j < 3) (ne : j ≠ i) : ¬3 ∣ x+j := by
    intro h
    have := split hj ne Nat.prime_three (by decide) h
    omega
  have t : 3 ∣ x+i := by
    by_cases h : 3 ∣ x
    · by_cases i0 : i=0
      · simpa [i0]
      exact (three 0 (by decide) (Ne.symm i0) h).elim
    by_cases h' : 3 ∣ x+1
    · by_cases i1 : i=1
      · simpa [i1]
      exact (three 1 (by decide) (Ne.symm i1) h').elim
    by_cases i2 : i=2
    · omega
    exact (three 2 (by decide) (Ne.symm i2) (by omega)).elim
  have two : 2 ∣ x+i := by
    have d : 2 ∣ (x+i)*(y+i) := eq ▸ dvd_mul_left _ _
    exact (Nat.prime_two.dvd_mul.mp d).elim id ((same_div hx hy same hi Nat.prime_two).mpr)
  have odd (j : ℕ) (hj : j < 3) (ne : j ≠ i) (h : (x+j)%2=1) :
      (x+j)%8=1 ∨ (x+j)%8=7 :=
    odd_residue h (fun _ pp g f => split hj ne pp g f)
  have atHalf (j : ℕ) (hj : j < 3) (ne : j ≠ i) (h : (x+j)%4=2) :
      (x+j)/2%8=1 ∨ (x+j)/2%8=7 :=
    odd_residue (by omega) (fun _ pp g f =>
      split hj ne pp g (f.trans (Nat.div_dvd_of_dvd (by omega))))
  refine ⟨by omega,?_,?_⟩
  · rintro rfl
    have left := odd 0 (by decide) (by decide) (by omega)
    have right := odd 2 (by decide) (by decide) (by omega)
    have five : 5 ∣ x+1 := by
      by_contra bad
      have miss (j : ℕ) (hj : j < 3) (ne : j ≠ 1) : ¬5 ∣ x+j := by
        intro h
        have := split hj ne (by decide : Nat.Prime 5) (by decide) h
        omega
      have a := miss 0 (by decide) (by decide)
      have c := miss 2 (by decide) (by decide)
      have mx := same_div hx hy same (j:=0) (by decide) (by decide : Nat.Prime 5)
      have my := same_div hx hy same (j:=1) (by decide) (by decide : Nat.Prime 5)
      have mz := same_div hx hy same (j:=2) (by decide) (by decide : Nat.Prime 5)
      have m := congrArg (fun n : ℕ => n%5) eq
      change b^2*2%5 = (x+1)*(y+1)%5 at m
      rw [Nat.mul_mod,Nat.pow_mod,Nat.mul_mod (x+1)] at m
      have test : ∀ r s v : Fin 5, (r.val=2 ∨ r.val=3) → (s.val=2 ∨ s.val=3) →
          v.val^2%5*(2%5)%5 ≠ r.val*s.val%5 := by decide
      exact test ⟨(x+1)%5,by omega⟩ ⟨(y+1)%5,by omega⟩ ⟨b%5,by omega⟩
        (by change (x+1)%5=2 ∨ (x+1)%5=3;omega)
        (by change (y+1)%5=2 ∨ (y+1)%5=3;omega) m
    omega
  · intro hi1
    by_cases h : 4 ∣ x+i
    · left
      have mid := odd 1 (by decide) (Ne.symm hi1) (by omega)
      rcases (show i=0 ∨ i=2 by omega) with rfl|rfl
      · have := atHalf 2 (by decide) (by decide) (by omega)
        omega
      · have := atHalf 0 (by decide) (by decide) (by omega)
        omega
    exact .inr h

#print axioms two_constraint
end ErdosWoods.Three.Benelux.Overlap
