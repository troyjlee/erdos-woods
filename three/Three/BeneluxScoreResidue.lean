import Three.BeneluxScorePrimes

/-!
# A squarefree residue condition for the endpoint multiplier

The endpoint quotients cannot both be squares. The squarefree part of
a nonsquare quotient is supported on s+1 and coprime to the center.
The other quotient contributes a prime of s+1 outside this part.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem endpoint_no_squares {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    ¬ (∃ u v : ℕ, y = x*u^2 ∧ y+2 = (x+2)*v^2) := by
  rintro ⟨u,v,l,r⟩
  have h := Overlap.positions (by omega) lt same (i:=0) (j:=2) (by decide) (by decide)
  change ¬IsSquare (x*y*((x+2)*(y+2))) at h
  exact h ⟨x*u*((x+2)*v),by rw [r,l]; ring⟩

private theorem nonsquare_residue {x s A B : ℕ} (large : 1 < B) (cp : A.Coprime B)
    (support : ∀ p : ℕ, p.Prime → p ∣ A*B → p ∣ s+1 ∧ ¬p ∣ x+1)
    (ns : ¬∃ u : ℕ, A = u^2) (res : 2*A ≡ 2 [MOD s*(x+1)]) :
    ∃ d z : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧
      d.Coprime (x+1) ∧ 2*d*z^2 ≡ 2 [MOD s*(x+1)] := by
  obtain ⟨z,d,eq,sq⟩ := exists_sq_mul_squarefree A
  have da : d ∣ A := eq ▸ dvd_mul_left _ _
  have here (p : ℕ) (hp : p.Prime) (pd : p ∣ d) :=
    support p hp (dvd_mul_of_dvd_left (pd.trans da) B)
  have sd : d ∣ s+1 := by
    rw [←Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff (by omega)]
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact pr.mem_primeFactors (here p pr (Nat.dvd_of_mem_primeFactors hp)).1 (by omega)
  have first : 1 < d := by
    have pos := sq.ne_zero
    by_contra! h
    exact ns ⟨z,by simpa [show d=1 by omega] using eq.symm⟩
  have last : d < s+1 := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) sd)
    intro full
    obtain ⟨p,pr,pb⟩ := Nat.exists_prime_and_dvd (show B ≠ 1 by omega)
    have pd := (support p pr (dvd_mul_of_dvd_right pb A)).1
    rw [←full] at pd
    have g := Nat.dvd_gcd (pd.trans da) pb
    rw [cp.gcd_eq_one] at g
    exact pr.ne_one (Nat.eq_one_of_dvd_one g)
  refine ⟨d,z,first,last,sq,sd,?_,?_⟩
  · exact Nat.coprime_of_dvd (fun p hp pd => (here p hp pd).2)
  rw [mul_assoc,mul_comm d,eq]
  exact res

/-- A general necessary condition for both endpoints to divide. -/
theorem endpoint_residue {x y s : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s) :
    ∃ d z : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧
      d.Coprime (x+1) ∧ 2*d*z^2 ≡ 2 [MOD s*(x+1)] := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  by_cases us : ∃ u : ℕ, U = u^2
  · have ws : ¬∃ v : ℕ, W = v^2 := by
      obtain ⟨u,hu⟩ := us
      rintro ⟨v,hv⟩
      exact endpoint_no_squares hx lt same ⟨u,v,by rw [l,hu],by rw [r,hv]⟩
    rw [mul_comm U W] at support
    apply nonsquare_residue up cp.symm support ws
    have g : 2*W = 2 + s*(x+1)*x := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
      linarith only [e,r]
    rw [g]
    simp [Nat.ModEq]
  apply nonsquare_residue wp cp support us
  have f : 2*U = 2 + s*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  rw [f]
  simp [Nat.ModEq]

#print axioms endpoint_no_squares
#print axioms endpoint_residue
end ErdosWoods.Three.Benelux.Shared
