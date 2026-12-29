import Three.BeneluxTripleParity
import Three.BeneluxTripleProduct

/-!
# The two fresh-prime products of overlapping pairs

The part of either product that is not supplied by the opposite
endpoint is identical in both pairs. It is coprime to all three entries.
A bound on the parts meeting the nearby outside entries therefore
suffices for the three-term conjecture.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

/-- Gap primes that divide none of the three entries. -/
def outside (x y : ℕ) : ℕ :=
  ∏ p ∈ (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1 ∧ ¬p ∣ y+2), p

private theorem product_coprime {n : ℕ} {s : Finset ℕ}
    (h : ∀ p ∈ s, Nat.Prime p ∧ ¬p ∣ n) : Nat.Coprime (∏ p ∈ s, p) n := by
  apply Nat.Coprime.symm
  exact disjoint_prod fun p hp =>
    ((h p hp).1.coprime_iff_not_dvd.mpr (h p hp).2).symm

theorem outside_coprime (x y : ℕ) :
    (outside x y).Coprime (y*(y+1)*(y+2)) := by
  apply product_coprime
  intro p hp
  obtain ⟨d,a,b,c⟩ := Finset.mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors d
  exact ⟨pp,by simp [pp.dvd_mul,a,b,c]⟩

private theorem cop (y : ℕ) : Nat.Coprime (oddRad (y+2)) (oddRad y) := by
  apply product_coprime
  intro p hp
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
  have pr := Nat.prime_of_mem_primeFactors mem
  refine ⟨pr,fun h => ?_⟩
  have two : p ∣ 2 := by
    simpa using Nat.dvd_sub (Nat.dvd_of_mem_primeFactors mem) (h.trans (odd_dvd y))
  exact ne ((Nat.dvd_prime Nat.prime_two).mp two |>.resolve_left pr.ne_one)

theorem split {x y : ℕ} (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors) :
    fresh x y = oddRad (y+2)*outside x y ∧
    fresh (x+1) (y+1) = oddRad y*outside x y := by
  constructor
  · let S := (y-x).primeFactors.filter (fun p => ¬p ∣ y ∧ ¬p ∣ y+1)
    have first : S.filter (fun p => p ∣ y+2) = (y+2).primeFactors.erase 2 := by
      ext p
      constructor
      · intro hp
        obtain ⟨d,a,b⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_erase.mpr ⟨by rintro rfl; omega,Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors d,(Finset.mem_filter.mp hp).2,by omega⟩⟩
      intro hp
      obtain ⟨dv,h1,h2⟩ := odd_mem hp
      have dx := Nat.dvd_of_mem_primeFactors (right (Finset.mem_erase.mp hp).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2,
          by simpa using Nat.dvd_sub dv dx,by omega⟩,
        fun h => h2 (by simpa using Nat.dvd_sub dv h),
        fun h => h1 (by simpa using Nat.dvd_sub dv h)⟩,dv⟩
    change (∏ p ∈ S, p) = _
    rw [←Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ y+2) (fun p => p),first]
    simp only [oddRad,outside,S,Finset.filter_filter,and_assoc]
  · let S := (y-x).primeFactors.filter (fun p => ¬p ∣ y+1 ∧ ¬p ∣ y+2)
    have first : S.filter (fun p => p ∣ y) = y.primeFactors.erase 2 := by
      ext p
      constructor
      · intro hp
        obtain ⟨d,a,b⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_erase.mpr ⟨by rintro rfl; omega,Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors d,(Finset.mem_filter.mp hp).2,by omega⟩⟩
      intro hp
      obtain ⟨dv,h1,h2⟩ := odd_mem hp
      have dx := Nat.dvd_of_mem_primeFactors (left (Finset.mem_erase.mp hp).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2,
          Nat.dvd_sub dv dx,by omega⟩,
        fun h => h1 (by simpa using Nat.dvd_sub h dv),
        fun h => h2 (by simpa using Nat.dvd_sub h dv)⟩,dv⟩
    unfold fresh
    rw [Nat.add_sub_add_right]
    change (∏ p ∈ S, p) = _
    rw [←Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ y) (fun p => p),first]
    simp only [oddRad,outside,S,Finset.filter_filter,and_comm]

/-- The common multiplier can be read directly from the two products. -/
theorem common {x y : ℕ} (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors) :
    Nat.gcd (fresh x y) (fresh (x+1) (y+1)) = outside x y := by
  obtain ⟨L,R⟩ := split lt left right
  rw [L,R,Nat.gcd_mul_right,(cop y).gcd_eq_one,one_mul]

theorem project {x y : ℕ} (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors) :
    Nat.gcd (fresh x y) (y+2) = oddRad (y+2) ∧
    Nat.gcd (fresh (x+1) (y+1)) y = oddRad y := by
  obtain ⟨L,R⟩ := split lt left right
  have c := outside_coprime x y
  have ce := c.of_dvd_right (dvd_mul_left (y+2) (y*(y+1)))
  have ca := c.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right y (y+1)) (y+2))
  rw [L,R,ce.gcd_mul_right_cancel,ca.gcd_mul_right_cancel,
      Nat.gcd_eq_left_iff_dvd.mpr (odd_dvd _),Nat.gcd_eq_left_iff_dvd.mpr (odd_dvd _)]
  exact ⟨rfl,rfl⟩

#print axioms common
#print axioms project

theorem gap_six {x y : ℕ} (hx : 0 < x)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) : 6 ∣ y-x := by
  have step (p : ℕ) (pr : p.Prime) (i : ℕ) (hi : i < 3) (h : p ∣ x+i) :
      p ∣ y-x := by
    have mem := (same i hi).subset (Nat.mem_primeFactors.mpr ⟨pr,h,by omega⟩)
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub (Nat.dvd_of_mem_primeFactors mem) h
  have two : 2 ∣ y-x := by
    by_cases t : 2 ∣ x
    · exact step 2 Nat.prime_two 0 (by decide) t
    exact step 2 Nat.prime_two 1 (by decide) (by omega)
  have three : 3 ∣ y-x := by
    by_cases t : 3 ∣ x
    · exact step 3 Nat.prime_three 0 (by decide) t
    by_cases u : 3 ∣ x+1
    · exact step 3 Nat.prime_three 1 (by decide) u
    exact step 3 Nat.prime_three 2 (by decide) (by omega)
  omega

/-- Only the primes dividing the outside neighbour matter. One of the
two matching pairs must violate the corresponding oriented inequality. -/
theorem obstruction {x y : ℕ} (lt : x < y)
    (left : y.primeFactors ⊆ x.primeFactors)
    (right : (y+2).primeFactors ⊆ (x+2).primeFactors) (hy : 2 < y) :
    oddRad y < Nat.gcd (fresh x y) (y+2) ∨
    oddRad (y+2) < Nat.gcd (fresh (x+1) (y+1)) y := by
  obtain ⟨a,b⟩ := project lt left right
  rw [a,b]
  exact (endpoints hy).lt_or_gt

/-- It suffices to check pairs whose gap is a multiple of six and to bound only
the part of the gap meeting the relevant outside entry. -/
theorem sufficient
    (test : ∀ a b : ℕ, 0 < a → a < b → 6 ∣ b-a →
      a.primeFactors = b.primeFactors → (a+1).primeFactors = (b+1).primeFactors →
      Nat.gcd (fresh a b) (b+2) ≤ oddRad b ∧
      Nat.gcd (fresh a b) (b-1) ≤ oddRad (b+1)) :
    ∀ x y : ℕ, (∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) → x = y := by
  apply of_ordered
  intro x y hx lt hy same
  have a : x.primeFactors = y.primeFactors := same 0 (by decide)
  have b := same 1 (by decide)
  have c := same 2 (by decide)
  have six := gap_six hx same
  rcases obstruction lt a.symm.subset c.symm.subset hy with l|r
  · exact l.not_ge (test x y hx lt six a b).1
  exact r.not_ge (by simpa using
    (test (x+1) (y+1) (by omega) (by omega) (by simpa using six) b c).2)

#print axioms gap_six
#print axioms obstruction
#print axioms sufficient

end ErdosWoods.Three.Benelux.Shared
