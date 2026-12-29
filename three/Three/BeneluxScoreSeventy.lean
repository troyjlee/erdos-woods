import Three.BeneluxScorePrimes

/-!
# The endpoint multiplier 77

Each quotient is congruent to one modulo 385 and its squarefree
part divides 78. Testing these eight divisors modulo 5, 7, and 11
leaves only one as the possible squarefree part.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem residues : ∀ d : Fin 79, d.val ∣ 78 →
    (∃ u : Fin 5, u.val^2*d.val % 5 = 1) →
    (∃ u : Fin 7, u.val^2*d.val % 7 = 1) →
    (∃ u : Fin 11, u.val^2*d.val % 11 = 1) →
    d.val = 1 := by decide +kernel

private theorem square_78 {N : ℕ} (supp : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ 78)
    (h : N ≡ 1 [MOD 385]) : ∃ u : ℕ, N = u^2 := by
  obtain ⟨u,d,e,sq⟩ := exists_sq_mul_squarefree N
  have dvd : d ∣ 78 := by
    rw [←Nat.prod_primeFactors_of_squarefree sq,
      Nat.prod_primeFactors_dvd_iff (by decide : 78 ≠ 0)]
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have pd : p ∣ N := e ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (u^2)
    exact pr.mem_primeFactors (supp p pr pd) (by decide)
  have test (q : ℕ) (b : 1 < q) (f : q ∣ 385) :
      ∃ v : Fin q, v.val^2*d % q = 1 := by
    refine ⟨⟨u % q, Nat.mod_lt _ (by omega)⟩,?_⟩
    have m : u % q ≡ u [MOD q] := Nat.mod_mod _ _
    have l : (u%q)^2*d ≡ 1 [MOD q] :=
      ((m.pow 2).mul_right d).trans (by rw [e];exact h.of_dvd f)
    exact Eq.trans l (Nat.mod_eq_of_lt b)
  have hi := Nat.le_of_dvd (by decide : 0 < 78) dvd
  have one : d = 1 := residues ⟨d,by omega⟩ dvd
    (test 5 (by decide) (by decide)) (test 7 (by decide) (by decide))
    (test 11 (by decide) (by decide))
  exact ⟨u,by simpa [one] using e.symm⟩

theorem seventy_seven {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*77) (five : 5 ∣ x+1) :
    (∃ u v : ℕ, y = x*u^2 ∧ y+2 = (x+2)*v^2) ∧ 77 ≤ (x+1)^2 := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨_,_,_,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x + x*(x+1)*(x+2)*77 := by omega
  have f : 2*U = 2 + (x+1)*(x+2)*77 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2 + x*(x+1)*77 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have fu : U ≡ 1 [MOD 385] := by
    have h : 385 ∣ (x+1)*(x+2)*77 :=
      Nat.mul_dvd_mul (dvd_mul_of_dvd_left five (x+2)) (dvd_refl 77)
    unfold Nat.ModEq
    omega
  have gw : W ≡ 1 [MOD 385] := by
    have h : 385 ∣ x*(x+1)*77 :=
      Nat.mul_dvd_mul (dvd_mul_of_dvd_right five x) (dvd_refl 77)
    unfold Nat.ModEq
    omega
  obtain ⟨u,hu⟩ := square_78 (fun p hp d => (support p hp (dvd_mul_of_dvd_left d W)).1) fu
  obtain ⟨v,hv⟩ := square_78 (fun p hp d => (support p hp (dvd_mul_of_dvd_right d U)).1) gw
  have big : 10 ≤ x+1 := by
    by_contra! h
    have tiny : x = 4 := by omega
    rw [tiny] at f
    have t : 17 ∣ U := by omega
    have no := (support 17 (by decide) (dvd_mul_of_dvd_left t W)).1
    exact (by decide : ¬17 ∣ 77+1) no
  exact ⟨⟨u,v,by rw [l,hu],by rw [r,hv]⟩,
    le_trans (by decide : 77 ≤ 10^2) (Nat.pow_le_pow_left big _)⟩

#print axioms seventy_seven
end ErdosWoods.Three.Benelux.Shared
