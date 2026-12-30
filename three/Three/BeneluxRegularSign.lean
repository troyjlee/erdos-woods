import Three.BeneluxRegularParity

/-! # The Jacobi sign on the second regular chain

Here t divides X²+1. The sign of 5 on the endpoint product is negative
for either orientation when the parameter is odd. -/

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

private theorem at_parameter {t : ℤ} {M : ℕ} (m : M%4=3) (odd : t.natAbs%8=1)
    (res : t∣(M:ℤ)-1) : J(t | M) = if 0≤t then 1 else -1 := by
  have a := jacobiSym.quadratic_reciprocity_if
    (by omega : t.natAbs%2=1) (by omega : M%2=1)
  have c : (M:ℤ) ≡ 1 [ZMOD (t.natAbs:ℤ)] := by
    rw [Int.natCast_natAbs]
    exact (Int.modEq_iff_dvd.mpr (by simpa using res : |t| ∣ (M:ℤ)-1)).symm
  rw [ite_eq_right (by omega),jacobiSym.mod_left' c,jacobiSym.one_left,Int.natCast_natAbs] at a
  split
  · next p => rwa [abs_of_nonneg p,eq_comm] at a
  next p =>
    rw [abs_of_nonpos (by omega),jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right (by omega),ite_eq_right (by omega)] at a
    linarith only [a]

theorem negative_five {t R : ℤ} {M : ℕ} (m : (M:ℤ) ≡ 5+2*t [ZMOD 8])
    (odd : t.natAbs%8=1) (res : t ∣ (M:ℤ)-1)
    (co : R.gcd (M:ℤ)=1) (localD : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ 5+2*t*R^4) :
    M%5=2 ∨ M%5=3 := by
  rw [Int.ModEq] at m
  have m4 : M%4=3 := by omega
  have j : J(5 | M)=J(-(2*t*R^4) | M) := jacobi_of_support (by omega) (by simpa using localD)
  have a := jacobiSym.quadratic_reciprocity_if (by decide : 5%2=1) (by omega : M%2=1)
  rw [ite_eq_right (by omega),Nat.cast_ofNat] at a
  have two : J(2 | M) * J(t | M) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight,
      at_parameter m4 odd res]
    split_ifs <;> omega
  rw [←a,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
    ite_eq_right (by omega),ite_eq_right (by omega),jacobiSym.mul_left,jacobiSym.mul_left,two,
    jacobiSym.pow_left,one_mul] at j
  have nz : J(R | M)≠0 := by
    intro q
    exact (jacobiSym.eq_zero_iff.mp q).2 co
  have neg : J((M:ℤ) | 5) < 0 := by
    rw [j]
    have h : 0 < J(R | M)^4 := by positivity
    linarith
  have c := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (Nat.mod_modEq M 5))
  rw [←c] at neg
  have test : ∀ i : Fin 5, J((i.val:ℤ) | 5) < 0 → i.val=2 ∨ i.val=3 := by decide +kernel
  exact test ⟨_,Nat.mod_lt _ (by decide)⟩ neg

private theorem odd_sq {X : ℤ} (odd : X%2=1) : X^2 ≡ 1 [ZMOD 8] := by
  rcases (show X ≡ 1 [ZMOD 8] ∨ X ≡ 3 [ZMOD 8] ∨ X ≡ 5 [ZMOD 8] ∨ X ≡ 7 [ZMOD 8]
    by simp only [Int.ModEq];omega) with a|a|a|a <;> exact (a.pow 2).trans (by decide)

private theorem unit_fourth {u : ℤ} (h : ¬ 5∣u) : u^4 ≡ 1 [ZMOD 5] := by
  rcases (show u ≡ 1 [ZMOD 5] ∨ u ≡ 2 [ZMOD 5] ∨ u ≡ 3 [ZMOD 5] ∨ u ≡ 4 [ZMOD 5]
    by simp only [Int.ModEq];omega) with a|a|a|a <;> exact (a.pow 4).trans (by decide)

theorem second_five {X R S t : ℤ} {M : ℕ}
    (ex : X=R*S) (hp : X^2-1 ≠ 0) (ox : X%2=1) (odd : t.natAbs%8=1) (d : t∣X^2+1)
    (eq : R^4-S^4=t*(X^2-1)) (me : (M:ℤ)*(X^2-1)=R^16*X^2-1)
    (support : ∀ p ∈ M.primeFactors, (p:ℤ) ∣ X^2-1) :
    (M%5=2 ∨ M%5=3) ∧ X^2 ≡ 1 [ZMOD 5] ∧ (t.natAbs%5=1 ∨ t.natAbs%5=4) := by
  let H := t*R^4+X^2+1
  let C := H*(R^8+1+H)+2
  have e : R^8-1=H*(X^2-1) := by
    unfold H
    linear_combination R^4*eq - (X^3+X^2*(R*S)+X*(R*S)^2+(R*S)^3)*ex
  have z : (M:ℤ)=R^16+(R^8+1)*H := by
    apply mul_right_cancel₀ hp
    linear_combination me+(R^8+1)*e
  have f : (M:ℤ)=5+2*t*R^4+(X^2-1)*C := by
    rw [z]
    unfold C H at *
    linear_combination (R^8+1+(t*R^4+X^2+1))*e
  have co : R.gcd (M:ℤ)=1 := by
    let g : ℤ := R.gcd (M:ℤ)
    have a : g∣(M:ℤ)*(X^2-1) := dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _
    have b : g∣R^16*X^2 := dvd_mul_of_dvd_left (dvd_pow (Int.gcd_dvd_left _ _) (by decide)) _
    have c := dvd_sub b a
    rw [show R^16*X^2-(M:ℤ)*(X^2-1)=1 by linarith only [me]] at c
    unfold g at c
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast c)
  have res : t ∣ (M:ℤ)-1 := by
    have h : t∣H := by unfold H;rw [add_assoc];exact dvd_add (dvd_mul_right _ _) d
    apply h.trans
    exact ⟨(R^8+1)*X^2,by linear_combination z+(R^8+1)*e⟩
  have a : M%5=2 ∨ M%5=3 := by
    apply negative_five (t:=t) _ odd res co
    · intro q hq
      have qm : (q:ℤ)∣M := by exact_mod_cast Nat.dvd_of_mem_primeFactors hq
      rw [f] at qm
      exact (dvd_add_left (dvd_mul_of_dvd_left (support q hq) C)).mp qm
    have rr : R^4 ≡ 1 [ZMOD 8] := by
      have no : ¬2∣R := fun h => (show ¬2∣X by omega) (by rw [ex];exact dvd_mul_of_dvd_left h _)
      simpa [←pow_mul] using (odd_sq (X:=R) (by omega)).pow 2
    rw [f]
    simpa using ((rr.mul_left (2*t)).add_left 5).add (((odd_sq ox).sub_right 1).mul_right C)
  have b : ¬5∣X := by
    intro h
    have c : (5:ℤ)∣(M:ℤ)-1 := by
      rw [show (M:ℤ)-1=X^2*((M:ℤ)-R^16) by linarith only [me]]
      exact dvd_mul_of_dvd_left (dvd_pow h (by decide)) _
    omega
  have fr := unit_fourth (u:=R) (fun q => b (by rw [ex]; exact dvd_mul_of_dvd_left q _))
  have v : (5:ℤ)∣(R^16-1) := by
    have u : R^16 ≡ 1 [ZMOD 5] := by simpa [←pow_mul] using fr.pow 4
    exact Int.modEq_iff_dvd.mp u.symm
  have p : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five
  have j : X^2 ≡ 1 [ZMOD 5] := by
    have l : (5:ℤ) ∣ ((M:ℤ)-1)*(X^2-1) := by
      rw [show ((M:ℤ)-1)*(X^2-1)=(R^16-1)*X^2 by linarith only [me]]
      exact dvd_mul_of_dvd_left v _
    exact (Int.modEq_iff_dvd.mpr ((p.dvd_mul.mp l).resolve_left (by omega))).symm
  have q : (M:ℤ) ≡ 2*t [ZMOD 5] := by
    rw [f]
    simpa using ((Int.modEq_zero_iff_dvd.mpr (dvd_refl (5:ℤ))).add
      (fr.mul_left (2*t))).add ((j.sub_right 1).mul_right C)
  rw [Int.ModEq] at q
  exact ⟨a,j,by omega⟩

#print axioms second_five
end ErdosWoods.Three.Benelux.Regular
