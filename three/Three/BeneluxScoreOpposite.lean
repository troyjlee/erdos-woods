import Three.BeneluxScoreResidue

/-!
# The prime from the opposite quotient

A prime q in the other endpoint quotient also divides the corresponding
entry of the smaller triple. Thus the residue modulus can be multiplied
by q. At multiplier 122 the two possible primes obstruct each other.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem opposite {x s A B t : ℕ} (bp : 1 < B) (cp : A.Coprime B)
    (sub : ∀ p : ℕ, p.Prime → p ∣ B → p ∣ t)
    (eq : 2*A = 2+s*(x+1)*t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ B ∧ ¬q ∣ A ∧ 2*A ≡ 2 [MOD s*(x+1)*q] := by
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
  refine ⟨q,pr,dv,?_,?_⟩
  · intro a
    have g := Nat.dvd_gcd a dv
    rw [cp.gcd_eq_one] at g
    exact pr.ne_one (Nat.eq_one_of_dvd_one g)
  obtain ⟨k,hk⟩ := sub q pr dv
  rw [eq,hk,←mul_assoc]
  simp [Nat.ModEq]

/-- The witness for the squarefree residue test carries a prime q
outside d, with the congruence holding modulo s(x+1)q. -/
theorem endpoint_residue_prime {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime (x+1) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ x+1 ∧ ¬q ∣ d ∧ 2*d*z^2 ≡ 2 [MOD s*(x+1)*q] := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have choice : ∃ A q : ℕ, A ∣ U*W ∧ (¬∃ u : ℕ, A = u^2) ∧
      q.Prime ∧ q ∣ U*W ∧ ¬q ∣ A ∧ 2*A ≡ 2 [MOD s*(x+1)*q] := by
    by_cases us : ∃ u : ℕ, U = u^2
    · have f : 2*W = 2+s*(x+1)*x := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
        linarith only [e,r]
      have sub (p : ℕ) (hp : p.Prime) (d : p ∣ U) : p ∣ x :=
        Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
          (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right d _) (by omega)))
      obtain ⟨q,pr,dv,miss,h⟩ := opposite up cp.symm sub f
      refine ⟨W,q,dvd_mul_left _ _,?_,pr,dvd_mul_of_dvd_left dv _,miss,h⟩
      obtain ⟨i,hi⟩ := us
      rintro ⟨j,hj⟩
      exact endpoint_no_squares hx lt same ⟨i,j,by rw [l,hi],by rw [r,hj]⟩
    have f : 2*U = 2+s*(x+1)*(x+2) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
      linarith only [e,l]
    have sub (p : ℕ) (hp : p.Prime) (d : p ∣ W) : p ∣ x+2 :=
      Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
        (hp.mem_primeFactors (show p ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right d _) (by omega)))
    obtain ⟨q,pr,dv,miss,h⟩ := opposite wp cp sub f
    exact ⟨U,q,dvd_mul_right _ _,us,pr,dvd_mul_of_dvd_right dv _,miss,h⟩
  obtain ⟨A,q,a,ns,pr,dv,miss,h⟩ := choice
  obtain ⟨z,d,f,sq⟩ := exists_sq_mul_squarefree A
  have da : d ∣ A := f ▸ dvd_mul_left _ _
  have here (p : ℕ) (hp : p.Prime) (pd : p ∣ d) := support p hp ((pd.trans da).trans a)
  have sd : d ∣ s+1 := by
    rw [← Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff (by omega)]
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    exact prime.mem_primeFactors (here p prime (Nat.dvd_of_mem_primeFactors hp)).1 (by omega)
  obtain ⟨qs,qx⟩ := support q pr dv
  have qd : ¬q ∣ d := fun t => miss (t.trans da)
  refine ⟨d,z,q,?_,?_,sq,sd,?_,pr,qs,qx,qd,?_⟩
  · have pos := sq.ne_zero
    by_contra! h'
    exact ns ⟨z,by simpa [show d=1 by omega] using f.symm⟩
  · exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) sd) (fun t => qd (t.symm ▸ qs))
  · exact Nat.coprime_of_dvd (fun p hp pd => (here p hp pd).2)
  rw [mul_assoc 2 d,mul_comm d,f]
  exact h

private theorem proper : ∀ d : Fin 123, 1 < d.val → d.val ∣ 123 →
    d.val = 3 ∨ d.val = 41 := by decide +kernel

private theorem reject {d q : ℕ} (no : ∀ z : Fin q, ¬ 2*d*z.val^2 ≡ 2 [MOD q])
    (hq : 0 < q) (z : ℕ) (h : 2*d*z^2 ≡ 2 [MOD q]) : False := by
  have e : z % q ≡ z [MOD q] := Nat.mod_mod _ _
  exact no ⟨z%q,Nat.mod_lt z hq⟩ (((e.pow 2).mul_left (2*d)).trans h)

/-- Since 123 = 3·41 and the two primes are mutual quadratic
nonresidues, neither choice of the opposite prime is possible. -/
theorem one_twenty_two {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*122) : False := by
  obtain ⟨d,z,q,lo,hi,_,sd,_,pr,qs,_,miss,h⟩ := endpoint_residue_prime hx lt same l r eq
  have hit : 2*d*z^2 ≡ 2 [MOD q] := h.of_dvd (dvd_mul_left _ _)
  have qlt : q < 123 := lt_of_le_of_ne (Nat.le_of_dvd (by decide : 0 < 123) qs)
    (by rintro rfl; exact (by decide : ¬ Nat.Prime 123) pr)
  have hd : d = 3 ∨ d = 41 := proper ⟨d,hi⟩ lo sd
  have hq : q = 3 ∨ q = 41 := proper ⟨q,qlt⟩ pr.one_lt qs
  have ne : d ≠ q := by rintro rfl; exact miss (dvd_refl _)
  rcases hd with rfl|rfl
  · have : q = 41 := by omega
    subst q
    exact reject (by decide +kernel) (by decide) z hit
  have : q = 3 := by omega
  subst q
  exact reject (by decide +kernel) (by decide) z hit

#print axioms endpoint_residue_prime
#print axioms one_twenty_two
end ErdosWoods.Three.Benelux.Shared
