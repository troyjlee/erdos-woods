import Three.BeneluxRecipCentre

/-!
# A splitting condition on the square part of s−2

If s−2=d n² with d squarefree, either 8 divides n and d is 2 modulo
16, or some odd prime p dividing n but not d has (d/p)=(2/p).
The prime also divides the smaller center, so it can be used in the
congruences on the endpoint quotients.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open scoped NumberTheorySymbols

private theorem cancel_root {p n e A d : ℕ} (hp : p.Prime) (sf : Squarefree d)
    (eq : d*n^2 = p^(2*e)*A) : ∃ u : ℕ, n = p^e*u ∧ A = d*u^2 := by
  have div : p^e ∣ n := by
    by_cases zero : n = 0
    · exact zero ▸ dvd_zero _
    have mul : p^(2*e) ∣ d*n^2 := ⟨A,eq⟩
    have low := (hp.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero sf.ne_zero (pow_ne_zero _ zero))).mp mul
    rw [Nat.factorization_mul sf.ne_zero (pow_ne_zero _ zero),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at low
    have small := (Nat.squarefree_iff_factorization_le_one sf.ne_zero).mp sf p
    exact (hp.pow_dvd_iff_le_factorization zero).mpr (by omega)
  obtain ⟨u,hu⟩ := div
  refine ⟨u,hu,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos : 0 < p^(2*e)) ?_⟩
  rw [←eq,hu,mul_pow,←pow_mul,mul_comm e 2]
  ring

private theorem symbol {p d u v : ℕ} (hp : p.Prime)
    (hu : ¬p ∣ u) (hv : ¬p ∣ v) (eq : d*u^2 ≡ 2*v^2 [MOD p]) :
    J(d | p) = J(2 | p) := by
  have f (w : ℕ) (hw : ¬p ∣ w) : J(w | p)^2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hw).symm.gcd_eq_one
  have h := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr eq)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,
    jacobiSym.pow_left,f u hu,f v hv,mul_one] using h

private theorem odd_part {u d : ℕ} (h : d*u^2%16 = 2) : d%16 = 2 := by
  have table : ∀ a b : Fin 16, a.val*b.val^2%16 = 2 → a.val = 2 := by decide
  apply table ⟨d%16,Nat.mod_lt _ (by decide)⟩ ⟨u%16,Nat.mod_lt _ (by decide)⟩
  exact Eq.trans ((show d%16 ≡ d [MOD 16] from Nat.mod_mod _ _).mul
    ((show u%16 ≡ u [MOD 16] from Nat.mod_mod _ _).pow 2)) h

/-- A prime in the square factor of s−2 must meet one of the two local
conditions. Neither condition uses an upper bound on the multiplier. -/
theorem centre_split {x y s d n : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (sf : Squarefree d) (dec : s = 2 + d*n^2) :
    (8 ∣ n ∧ 8 ∣ x+1 ∧ d%16 = 2) ∨
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∣ x+1 ∧ ¬p ∣ d ∧ J(d | p) = J(2 | p) := by
  obtain ⟨p,e,T,A,hp,he,hx',nt,sa,_,res,odd,even⟩ := centre_residue hx lt same l m r eq
  obtain ⟨u,hu,rfl⟩ := cancel_root hp sf (Nat.add_left_cancel (dec.symm.trans sa))
  have dn : p^e ∣ n := ⟨u,hu⟩
  have dx : p^e ∣ x+1 := ⟨T,hx'⟩
  by_cases h : p = 2
  · subst p
    obtain ⟨ge,dy⟩ := even rfl
    exact .inl ⟨(pow_dvd_pow 2 ge).trans dn,(pow_dvd_pow 2 ge).trans dx,odd_part dy⟩
  have pe : p ∣ p^e := dvd_pow_self _ he.ne'
  have nu : ¬p ∣ u := fun dv => odd h (dvd_mul_of_dvd_right (dvd_pow dv (by decide)) _)
  exact .inr ⟨p,hp,h,pe.trans dn,pe.trans dx,fun dv => odd h (dvd_mul_of_dvd_left dv _),
    symbol hp nu nt (res.of_dvd (dvd_pow_self _ (by omega)))⟩

/-- In particular, if s−2 is a square its root has a prime factor
congruent to 1 or 7 modulo eight. -/
theorem centre_square {x y s n : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (dec : s = 2 + n^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ x+1 ∧ (p%8 = 1 ∨ p%8 = 7) := by
  rcases centre_split hx lt same l m r eq squarefree_one
      (n:=n) (by simpa using dec) with h | ⟨p,hp,ne,pn,px,_,h⟩
  · exact False.elim ((by decide : ¬1%16 = (2:ℕ)) h.2.2)
  refine ⟨p,hp,pn,px,?_⟩
  rw [Nat.cast_one,jacobiSym.one_left,jacobiSym.at_two (hp.odd_of_ne_two ne),
      ZMod.χ₈_nat_eq_if_mod_eight] at h
  split_ifs at h <;> omega

#print axioms centre_split
#print axioms centre_square
end ErdosWoods.Three.Benelux.Shared
