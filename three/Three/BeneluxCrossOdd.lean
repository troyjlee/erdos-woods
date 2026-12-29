import Three.BeneluxTripleParity

/-!
# A reciprocity restriction on the odd parts of crossed endpoints

Order the starts by their residues, writing `x ≡ 0`, `y ≡ 6` modulo
eight. The odd parts of x and y+2 have fixed residues modulo four.
If their valuations have opposite parity, the odd part from the odd
valuation also has a fixed residue modulo eight.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cross
open scoped NumberTheorySymbols

private theorem jacobi_of_support {u v : ℤ} {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, (p:ℤ) ∣ u-v) : J(u | n) = J(v | n) := by
  have expand (z : ℤ) : J(z | n) = (n.primeFactorsList.map fun p => J(z | p)).prod := by
    have hs := jacobiSym.list_prod_right (a:=z) (l:=n.primeFactorsList)
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero)
    rwa [Nat.prod_primeFactorsList hn.ne'] at hs
  rw [expand, expand]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr
    (h p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))).symm

variable {a x y r : ℕ}

private theorem left (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ha : a%2 = 1) (eq : x = 2^r*a) (hb : (y+1)%2 = 1) :
    (if a%4 = 3 ∧ (y+1)%4 = 3 then (-1:ℤ) else 1) * J(2 | y+1)^r =
      J(-1 | y+1) := by
  have l : J((y+1:ℕ) | a) = 1 := by
    rw [← jacobiSym.one_left a]
    apply jacobi_of_support (by omega)
    intro p hp
    rw [Nat.cast_succ,add_sub_cancel_right]
    have d : a ∣ x := eq.symm ▸ dvd_mul_left _ _
    have u := Nat.primeFactors_mono d hx.ne' hp
    rw [show x.primeFactors = y.primeFactors from same 0 (by decide)] at u
    exact_mod_cast Nat.dvd_of_mem_primeFactors u
  have r : J(x | y+1) = J(-1 | y+1) := by
    apply jacobi_of_support (by omega)
    intro p hp
    rw [← same 1 (by decide)] at hp
    rw [sub_neg_eq_add]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have e := jacobiSym.quadratic_reciprocity_if ha hb
  rw [l] at e
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,← e,mul_comm] at r
  exact r

private theorem right (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (ha : a%2 = 1) (eq : x+2 = 2^r*a) (hb : (y+1)%2 = 1) :
    (if a%4 = 3 ∧ (y+1)%4 = 3 then -J(-1 | a) else J(-1 | a)) * J(2 | y+1)^r =
      1 := by
  have l : J((y+1:ℕ) | a) = J(-1 | a) := by
    apply jacobi_of_support (by omega)
    intro p hp
    rw [Nat.cast_succ,sub_neg_eq_add]
    have d : a ∣ x+2 := eq.symm ▸ dvd_mul_left _ _
    have u := Nat.primeFactors_mono d (by omega : x+2 ≠ 0) hp
    rw [same 2 (by decide)] at u
    rw [show (y:ℤ)+1+1 = ↑(y+2:ℕ) by omega]
    exact_mod_cast Nat.dvd_of_mem_primeFactors u
  have r : J((x+2:ℕ) | y+1) = 1 := by
    rw [← jacobiSym.one_left (y+1)]
    apply jacobi_of_support (by omega)
    intro p hp
    rw [← same 1 (by decide)] at hp
    rw [show (↑(x+2:ℕ):ℤ) - 1 = ↑(x+1:ℕ) by omega]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have e := jacobiSym.quadratic_reciprocity_if ha hb
  rw [l] at e
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,← e,mul_comm] at r
  exact r


private theorem middle {n : ℕ} (h : n%8 = 1 ∨ n%8 = 7) : J(2 | n) = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

theorem odd_parts {s u v : ℕ} (hx : 0 < x) (hy : 0 < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (h : x%8 = 0) (k : y%8 = 6)
    (ex : x = 2^r*u) (ey : y+2 = 2^s*v)
    (hu : u%2 = 1) (hv : v%2 = 1) :
    u%4 = 3 ∧ v%4 = 1 ∧ (Even r → Odd s → v%8 = 1) ∧ (Odd r → Even s → u%8 = 7) := by
  have h₁ := left hx hy same hu ex (by omega)
  rw [middle (by omega), one_pow, mul_one, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_eq_if_mod_four] at h₁
  have a : u%4 = 3 := by split_ifs at h₁ <;> omega
  have h₂ := right hy hx (fun i hi => (same i hi).symm) hv ey (by omega)
  rw [middle (by omega), one_pow, mul_one, jacobiSym.at_neg_one (Nat.odd_iff.mpr hv),
    ZMod.χ₄_nat_eq_if_mod_four] at h₂
  have b : v%4 = 1 := by split_ifs at h₂ <;> omega
  have L : J(x | v) = J(-2 | v) := by
    apply jacobi_of_support (by omega)
    intro p hp
    have div : v ∣ y+2 := ey.symm ▸ dvd_mul_left _ _
    have hvp := Nat.primeFactors_mono div (by omega : y+2 ≠ 0) hp
    rw [← same 2 (by decide)] at hvp
    rw [sub_neg_eq_add]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hvp
  have R : J((y+2:ℕ) | u) = J(2 | u) := by
    apply jacobi_of_support (by omega)
    intro p hp
    have div : u ∣ x := ex.symm ▸ dvd_mul_left _ _
    have hup := Nat.primeFactors_mono div hx.ne' hp
    rw [show x.primeFactors = y.primeFactors from same 0 (by decide)] at hup
    rw [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hup
  have reci : J(v | u) = J(u | v) := by
    simpa [b] using jacobiSym.quadratic_reciprocity_if hu hv
  rw [ex,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,
    jacobiSym.at_two (Nat.odd_iff.mpr hv),jacobiSym.at_neg_two (Nat.odd_iff.mpr hv),
    ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₈'_nat_eq_if_mod_eight] at L
  rw [ey,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,reci,
    jacobiSym.at_two (Nat.odd_iff.mpr hu),ZMod.χ₈_nat_eq_if_mod_eight] at R
  refine ⟨a,b,?_,?_⟩
  · intro er os
    split_ifs at L R <;> first | omega | simp only [er.neg_one_pow,os.neg_one_pow,one_pow,one_mul,neg_mul] at L R; omega
  · intro or' es
    split_ifs at L R <;> first | omega | simp only [or'.neg_one_pow,es.neg_one_pow,one_pow,one_mul,neg_mul] at L R; omega

#print axioms odd_parts

end ErdosWoods.Three.Benelux.Cross
