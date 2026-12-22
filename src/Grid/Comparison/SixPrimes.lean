module

public import Grid.Comparison.SixRows

/-!
# Prime valuations of the reduced fractions

The first coordinate is measured at the complement. The second is
the valuation of the absolute numerator times the denominator.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral

abbrev Site := ℕ × ℕ

def Ratio.exponents (r : Ratio) (p : ℕ) : Site :=
  (r.z.factorization p, (r.a*r.b).factorization p)

def vals (y p i : ℕ) := (y+i).factorization p

def removed (p : ℕ) (v : ℕ → ℕ) : ℕ :=
  if p = 3 ∧ 0 < v 0 then 1 else 0

def remaining (p : ℕ) (v : ℕ → ℕ) : ℕ :=
  (if p = 3 then 1 else 0) - removed p v

def places (p : ℕ) (v : ℕ → ℕ) : Row → Site
  | .left => (v 0 - removed p v, v 3 - removed p v + remaining p v)
  | .right => (v 3 - removed p v, v 0 - removed p v + remaining p v)
  | .first => (v 0 + v 2, 2*v 1)
  | .firstNeg => (2*v 1, v 0 + v 2)
  | .second => (v 1 + v 3, 2*v 2)
  | .secondNeg => (2*v 2, v 1 + v 3)

variable {y p : ℕ}

theorem exponent_three (hp : p.Prime) :
    Nat.factorization 3 p = if p = 3 then 1 else 0 := by
  split
  · subst p
    exact hp.factorization_self
  rename_i ne
  exact Nat.factorization_eq_zero_of_not_dvd
    (fun hd => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd))

theorem divisor_exp (hy : 0 < y) (hp : p.Prime) :
    (divisor y).factorization p = removed p (vals y p) := by
  unfold divisor removed vals
  rw [Nat.add_zero]
  split
  · rename_i h
    rw [exponent_three hp]
    have := Nat.prime_three.factorization_pos_of_dvd hy.ne' h
    split_ifs <;> subst_vars <;> simp_all
  rename_i h
  have e := Nat.factorization_eq_zero_of_not_dvd h
  by_cases eq : p = 3
  · subst p
    simp [e]
  simp [eq]

theorem divisor_dvd (y : ℕ) :
    divisor y ∣ y ∧ divisor y ∣ 3 ∧ divisor y ∣ y+3 := by
  unfold divisor
  split <;> omega

theorem divided_exp {n : ℕ} (hy : 0 < y) (hp : p.Prime) (h : divisor y ∣ n) :
    (n / divisor y).factorization p = n.factorization p - removed p (vals y p) := by
  rw [Nat.factorization_div h,Finsupp.tsub_apply,divisor_exp hy hp]

theorem Row.exponents (hy : 0 < y) (hp : p.Prime) (j : Row) :
    (ratio y j).exponents p = places p (vals y p) j := by
  have a := (primitive hy j).1
  have b := (primitive hy j).2.1
  have f : ((y+1)^2).factorization p = 2*vals y p 1 := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]; rfl
  have s : ((y+2)^2).factorization p = 2*vals y p 2 := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]; rfl
  have f' : (y*(y+2)).factorization p = vals y p 0 + vals y p 2 := by
    rw [Nat.factorization_mul hy.ne' (by omega),Finsupp.add_apply]; rfl
  have s' : ((y+1)*(y+3)).factorization p = vals y p 1 + vals y p 3 := by
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]; rfl
  obtain ⟨dy,d3,dz⟩ := divisor_dvd y
  unfold Ratio.exponents
  cases j with
  | left | right =>
    rw [Nat.factorization_mul a.ne' b.ne', Finsupp.add_apply]
    simp only [ratio,places,divided_exp hy hp dy,divided_exp hy hp d3,divided_exp hy hp dz,
      exponent_three hp, remaining]
    rw [Nat.add_comm (_ - _) (_ - _)]
    rfl
  | _ => simp only [ratio,places,one_mul,f,s,f',s']

theorem places_congr {u v : ℕ → ℕ} (h : ∀ i < 4, u i = v i) (j : Row) :
    places p u j = places p v j := by
  cases j <;> simp only [places,remaining,removed,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 3 (by decide)]

theorem small_exponents {i e : ℕ} (hy : 0 < y) (hp : p.Prime) (h : AtSite y p i e)
    (j : Row) : (Row.ratio y j).exponents p = places p (pattern p i e) j :=
  (j.exponents hy hp).trans (places_congr h.2 j)

def single (i e j : ℕ) := if i = j then e else 0

theorem large_exponents (hy : 0 < y) (hp : p ∈ (block y).primeFactors) (hl : 5 ≤ p) :
    ∃ i < 4, 0 < vals y p i ∧ (∀ k < 4, k ≠ i → vals y p k = 0) ∧
      ∀ j : Row, (Row.ratio y j).exponents p = places p (single i (vals y p i)) j := by
  obtain ⟨i, hi, dv, rest⟩ := unique_large hp hl
  have prime := Nat.prime_of_mem_primeFactors hp
  refine ⟨i, hi, prime.factorization_pos_of_dvd (by omega) dv, rest, ?_⟩
  intro j
  rw [j.exponents hy prime]
  apply places_congr
  intro k hk
  by_cases eq : i = k
  · subst k; simp [single]
  simp [single,eq,vals,rest k hk (Ne.symm eq)]

end ErdosWoods.Comparison.Four.Spectral
