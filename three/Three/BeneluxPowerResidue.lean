import Three.BeneluxPowerGap
import Three.BeneluxQuotFree
import Three.BeneluxScoreResidue

/-!
# A residue obstruction for higher powers at the endpoints

When the two endpoint quotients cannot both be nth powers, remove all
nth powers from one of them. The remaining factor has support omitting
a prime of the other endpoint, with a root condition modulo s and another
one incorporating the center and the missing prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ErdosWoods.Three.Benelux.Shared

private theorem remove_powers {n A : ℕ} (hn : 1<n) (ha : 0<A) :
    ∃ d z : ℕ, A=d*z^n ∧ (∀ p : ℕ, p.Prime → ¬ p^n ∣ d) := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases clear : ∀ p : ℕ, p.Prime → ¬ p^n ∣ A
    · exact ⟨A,1,by simp,clear⟩
    push Not at clear
    obtain ⟨p,hp,h⟩ := clear
    have big : 1 < p^n := Nat.one_lt_pow (by omega) hp.one_lt
    obtain ⟨d,z,r,k⟩ := ih (A/p^n) (Nat.div_lt_self ha big)
      (Nat.div_pos (Nat.le_of_dvd ha h) (by omega))
    refine ⟨d,p*z,?_,k⟩
    rw [←Nat.mul_div_cancel' h,r,mul_pow]
    ring

private theorem power_divisor {n d N : ℕ}
    (free : ∀ p : ℕ, p.Prime → ¬ p^n ∣ d)
    (cover : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ N) : d ∣ N^(n-1) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp dv
  by_cases kp : k=0
  · simp [kp]
  have gt : k<n := by
    by_contra! e
    exact free p hp ((Nat.pow_dvd_pow p e).trans dv)
  have dn := cover p hp ((dvd_pow_self p kp).trans dv)
  exact (Nat.pow_dvd_pow p (by omega : k≤n-1)).trans (pow_dvd_pow_of_dvd dn _)

private theorem nonpower {x s A B n T : ℕ} (hn : 1<n) (ap : 1<A) (bp : 1<B)
    (cp : A.Coprime B)
    (support : ∀ p : ℕ, p.Prime → p ∣ A*B → p ∣ s+1 ∧ ¬ p ∣ x+1)
    (other : ∀ p : ℕ, p.Prime → p ∣ B → p ∣ T)
    (ns : ¬∃ z : ℕ, A=z^n)
    (form : 2*A=2+s*(x+1)*T) (period : A ≡ 1 [MOD s]) :
    ∃ d z q : ℕ, 1<d ∧ d ∣ (s+1)^(n-1) ∧ (∀ p : ℕ, p.Prime → ¬p^n ∣ d) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ d*z ∧ ¬q ∣ x+1 ∧ d.Coprime (x+1) ∧
      (∀ p : ℕ, p.Prime → p ∣ z → p ∣ s+1) ∧
      d*z^n ≡ 1 [MOD s] ∧ 2*d*z^n ≡ 2 [MOD s*(x+1)*q] := by
  obtain ⟨d,z,e,free⟩ := remove_powers hn (by omega : 0<A)
  have da : d ∣ A := ⟨z^n,e⟩
  have za : z ∣ A := by rw [e]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have here (p : ℕ) (hp : p.Prime) (pd : p ∣ d) :=
    support p hp (dvd_mul_of_dvd_left (pd.trans da) B)
  obtain ⟨q,hq,qb⟩ := Nat.exists_prime_and_dvd (show B≠1 by omega)
  obtain ⟨qs,qx⟩ := support q hq (dvd_mul_of_dvd_right qb _)
  have qt := other q hq qb
  refine ⟨d,z,q,?_,power_divisor free (fun p hp pd => (here p hp pd).1),free,hq,qs,
    ?_,qx,Nat.coprime_of_dvd (fun p hp pd => (here p hp pd).2),?_,by rwa [←e],?_⟩
  · by_contra! small
    have dn : d≠0 := by rintro rfl; simp at e; omega
    exact ns ⟨z,by simpa [show d=1 by omega] using e⟩
  · intro bad
    have qa : q ∣ A := (hq.dvd_mul.mp bad).elim (·.trans da) (·.trans za)
    exact hq.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd qa qb)
  · exact fun p hp pz => (support p hp (dvd_mul_of_dvd_left (pz.trans za) _)).1
  rw [mul_assoc 2,←e,form]
  simpa using (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left (s*(x+1)) qt)).add_left 2

/-- An obstruction valid for n=2,3 at every large start, and for all
higher powers simultaneously in the stated range for the multiplier. -/
theorem power_residue {x y s n : ℕ} (hx : 1000 ≤ x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2) (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (hn : 1<n) (use_n : n≤3 ∨ 64*s≤x^8) :
    ∃ d z q : ℕ, 1<d ∧ d ∣ (s+1)^(n-1) ∧ (∀ p : ℕ, p.Prime → ¬p^n ∣ d) ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ d*z ∧ ¬q ∣ x+1 ∧ d.Coprime (x+1) ∧
      (∀ p : ℕ, p.Prime → p ∣ z → p ∣ s+1) ∧
      d*z^n ≡ 1 [MOD s] ∧ 2*d*z^n ≡ 2 [MOD s*(x+1)*q] := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  have xy : y.primeFactors ⊆ x.primeFactors := (same 0 (by decide)).symm.subset
  have other := (same 2 (by decide)).symm.subset
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt xy other l r eq
  have e : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  by_cases us : ∃ u : ℕ, U = u^n
  · obtain ⟨u,hu⟩ := us
    have fail : ¬∃ v : ℕ, W = v^n := by
      rintro ⟨v,hv⟩
      rw [hu] at l
      rw [hv] at r
      rcases use_n with low|low
      · rcases (show n=2 ∨ n=3 by omega) with h|h
        · subst n
          exact endpoint_no_squares (by omega) lt same ⟨u,v,l,r⟩
        subst n
        exact Powers.no_two_cubes (i:=0) (j:=2) hx lt (by decide) (by decide) l r
      have t := Powers.coprime_exponents (i:=0) (j:=2)
        (by omega) lt same (by decide) (by decide) l r eq (.inr ⟨hx,low⟩)
      exact hn.ne (by simpa using t.gcd_eq_one.symm)
    rw [mul_comm U W] at support
    have e' : 2*W=2+s*(x+1)*x := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
      linarith only [r,e]
    refine nonpower hn wp up cp.symm support ?_ fail e' (period_even (m:=x) (by
      linarith only [e']))
    intro p hp pu
    apply Nat.dvd_of_mem_primeFactors (xy (hp.mem_primeFactors _ (by omega)))
    rw [l]
    exact dvd_mul_of_dvd_right pu _
  have e' : 2*U=2+s*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x)
    linarith only [l,e]
  refine nonpower hn up wp cp support ?_ us e' (period_even (m:=x+1) (by
    linarith only [e']))
  intro p hp pw
  apply Nat.dvd_of_mem_primeFactors (other (hp.mem_primeFactors _ (by omega)))
  rw [r]
  exact dvd_mul_of_dvd_right pw _

#print axioms power_residue
end ErdosWoods.Three.Benelux.Shared
