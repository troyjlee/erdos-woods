import Three.BeneluxTraceJacobi

/-!
# A square test using all odd denominators

If a positive integer has a prime of odd multiplicity, choose the denominator
by CRT to detect that prime alone. The residue 5 modulo 8 detects the prime 2.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open scoped NumberTheorySymbols

theorem symbol_move {a u v : ℕ} (ha : 0<a) (hu : u%2=1)
    (e : u%8=v%8) (h : u ≡ v [MOD a]) : J((a:ℤ) | u) = J((a:ℤ) | v) := by
  have hv : v%2=1 := by omega
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have om := Nat.odd_iff.mp odd
  have b := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (h.of_dvd (dvd_mul_left _ _)))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.mul_left,
    jacobiSym.pow_left,jacobiSym.pow_left,jacobiSym.at_two (Nat.odd_iff.mpr hu),
    jacobiSym.at_two (Nat.odd_iff.mpr hv),ZMod.χ₈_nat_eq_if_mod_eight,
    ZMod.χ₈_nat_eq_if_mod_eight,e,←jacobiSym.quadratic_reciprocity_if om hu,
    ←jacobiSym.quadratic_reciprocity_if om hv,b,show u%4=v%4 by omega,hu,hv]

private theorem detect {p a : ℕ} (hp : p.Prime) (ha : 0<a) (cp : p.Coprime a) :
    ∃ n : ℕ, n%2=1 ∧ J((p:ℤ) | n) = -1 ∧ J((a:ℤ) | n) = 1 := by
  rcases hp.eq_two_or_odd with rfl|odd
  · obtain ⟨n,hn,h⟩ := Nat.chineseRemainder (cp.pow_left 3) 5 1
    have e : n%8=5 := hn
    have o : n%2=1 := by omega
    have am := Nat.odd_iff.mp (Nat.coprime_two_left.mp cp)
    have f := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr h)
    rw [Nat.cast_one,jacobiSym.one_left] at f
    refine ⟨n,o,?_,?_⟩
    · rw [Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr o),ZMod.χ₈_nat_eq_if_mod_eight,e,o]
      decide
    rw [←jacobiSym.quadratic_reciprocity_if am o,ite_eq_right (by omega),f]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by
    rw [ZMod.ringChar_zmod_n];omega)
  have ct : p.Coprime 8 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right 3
  obtain ⟨n,hn,h⟩ := Nat.chineseRemainder (ct.mul_right cp) r.val 1
  have e : n%8=1 := h.of_dvd (dvd_mul_right _ _)
  have o : n%2=1 := by omega
  refine ⟨n,o,?_,(symbol_move ha o e (h.of_dvd (dvd_mul_left _ _))).trans (jacobiSym.one_right _)⟩
  rw [←jacobiSym.quadratic_reciprocity_if odd o,ite_eq_right (by omega),
    jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hn),←jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_neg_one_iff' p).mpr (by simpa using hr)

theorem square_test {a : ℕ} (pos : 0<a)
    (ok : ∀ n : ℕ, n%2=1 → 0≤J((a:ℤ) | n)) : IsSquare a := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p hp
  rcases Nat.even_or_odd (a.factorization p) with even|odd
  · exact even
  obtain ⟨n,o,f,h⟩ := detect hp (Nat.ordCompl_pos p pos.ne') (Nat.coprime_ordCompl hp pos.ne')
  have b := ok n o
  have e := congrArg (fun t : ℕ => J((t:ℤ) | n)) (Nat.ordProj_mul_ordCompl_eq_self a p)
  change J(((p^a.factorization p*(a / p^a.factorization p):ℕ):ℤ) | n)=J((a:ℤ) | n) at e
  rw [Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left,f,h,odd.neg_one_pow] at e
  omega

#print axioms square_test
end ErdosWoods.Three.Benelux.Vieta
