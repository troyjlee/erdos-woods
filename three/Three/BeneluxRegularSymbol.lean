import Three.BeneluxRegularParity

/-! # Reciprocity from the endpoint support

The odd part of the parameter is detected by the symbol of 5 on the
endpoint quotients. If 5 divides the parameter the argument instead
uses the quotient by 5 and the symbol of 1. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Regular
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

private theorem reciprocity {t : ℤ} {N : ℕ} (n : N%4=1) (odd : t%2=1) :
    J(t | N) = J((N:ℤ) | t.natAbs) := by
  have s := jacobiSym.quadratic_reciprocity_if
    (by omega : t.natAbs%2=1) (by omega : N%2=1)
  rw [ite_eq_right (by omega),Int.natCast_natAbs] at s
  rw [s]
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p]
  rw [abs_of_nonpos p,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_eq_if_mod_four,ite_eq_left n,ite_eq_right (by omega),one_mul]

private theorem transfer {t R d : ℤ} {N : ℕ} (n : N%4=1) (odd : t%2=1)
    (res : t ∣ (N:ℤ)-d)
    (localD : ∀ p ∈ N.primeFactors, (p:ℤ) ∣ d+2*t*R^4) :
    J(d | N) = J(2 | N) * J(d | t.natAbs) * J(R | N)^4 := by
  have a : J(d | N)=J(-(2*t*R^4) | N) := by
    exact jacobi_of_support (by omega) (by simpa using localD)
  rw [a,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
    ite_eq_left n,ite_eq_right (by omega),one_mul,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,
    reciprocity n odd]
  have c : (N:ℤ) ≡ d [ZMOD (t.natAbs:ℤ)] := by
    rw [Int.natCast_natAbs]
    exact (Int.modEq_iff_dvd.mpr (by simpa using res : |t| ∣ (N:ℤ)-d)).symm
  rw [jacobiSym.mod_left' c]

theorem sign_five {t R : ℤ} {M : ℕ} (m : M%8=1) (odd : t%2=1)
    (res : t ∣ (M:ℤ)-5)
    (localD : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ 5+2*t*R^4)
    (mf : (M:ℤ) ≡ 2*t [ZMOD 5]) : 5∣t := by
  have e := transfer (by omega : M%4=1) odd res localD
  have b : J(2 | M) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have f : J(5 | M) = -J(t | 5) := by
    have q := jacobiSym.quadratic_reciprocity_if (by decide : 5%2=1)
      (by omega : M%2=1)
    rw [ite_eq_right (by omega),Nat.cast_ofNat] at q
    rw [←q,jacobiSym.mod_left' (b:=5) mf,jacobiSym.mul_left,
      jacobiSym.at_two (by decide : Odd 5),ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have r : J(5 | t.natAbs) = J(t | 5) := (reciprocity (by decide : 5%4=1) odd).symm
  rw [b,f,r] at e
  have z : J(t | 5)=0 :=
    (mul_eq_zero.mp (show J(t | 5) * (1+J(R | M)^4)=0 by linarith only [e])).resolve_right
      (by positivity)
  have u := (jacobiSym.eq_zero_iff.mp z).2
  change t.natAbs.gcd 5 ≠ 1 at u
  have h := (Nat.prime_five.coprime_iff_not_dvd).not.mp
    (show ¬ Nat.Coprime 5 t.natAbs from fun h => u h.symm.gcd_eq_one)
  simpa using Int.natCast_dvd.mpr (not_not.mp h)

theorem sign_unit {t R : ℤ} {N : ℕ} (n : N%8=5) (odd : t%2=1)
    (res : t ∣ (N:ℤ)-1)
    (localD : ∀ p ∈ N.primeFactors, (p:ℤ) ∣ 1+2*t*R^4) : False := by
  have e := transfer (by omega : N%4=1) odd res localD
  have b : J(2 | N) = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [b,jacobiSym.one_left,jacobiSym.one_left] at e
  nlinarith only [e,sq_nonneg (J(R | N)^2)]

#print axioms sign_five
#print axioms sign_unit
end ErdosWoods.Three.Benelux.Regular
