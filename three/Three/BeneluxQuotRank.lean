import Three.BeneluxQuotPosition

/-!
# Four multiplicatively independent integers in a dividing triple

The three column quotients and s+1 freely generate a commutative
multiplicative monoid. In particular the prime valuation vectors of the three
quotients do not rationally span the valuation vector of s+1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem exponent_compare {p t i a : ℕ} (hp : 1 < p) (cp : p.Coprime t)
    (dv : p^i ∣ p^a * t) : i ≤ a := by
  have le := Nat.le_of_dvd (show 0 < p^a by positivity) ((cp.pow_left i).dvd_of_dvd_mul_right dv)
  by_contra! lt
  exact (Nat.pow_lt_pow_right hp lt).not_ge le

private theorem cancel_powers {U V W M : ℕ} (up : 1<U) (vp : 1<V) (wp : 1<W) (mp : 0<M)
    (uw : U.Coprime W) (uv : U.Coprime V) (wv : W.Coprime V)
    (free : ∀ n a b c : ℕ, 0<n → U^a*V^b*W^c ≠ M^n)
    {i j k l a b c d : ℕ} (dl : d ≤ l)
    (h : U^i*V^j*W^k*M^l = U^a*V^b*W^c*M^d) :
    i=a ∧ j=b ∧ k=c ∧ l=d := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le dl
  rw [add_comm d,pow_add,←mul_assoc] at h
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos mp) h
  have ia : i ≤ a := by
    apply exponent_compare up ((uv.pow_right b).mul_right (uw.pow_right c))
    rw [←mul_assoc,←eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have jb : j ≤ b := by
    apply exponent_compare vp ((uv.symm.pow_right a).mul_right (wv.symm.pow_right c))
    rw [←mul_assoc,mul_comm (V^b),←eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have kc : k ≤ c := by
    apply exponent_compare wp ((uw.symm.pow_right a).mul_right (wv.pow_right b))
    rw [mul_comm (W^c),←eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨a',rfl⟩ := Nat.exists_eq_add_of_le ia
  obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le jb
  obtain ⟨c',rfl⟩ := Nat.exists_eq_add_of_le kc
  have t : M^z=U^a'*V^b'*W^c' := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<U^i*V^j*W^k)
    rw [eq,pow_add,pow_add,pow_add]
    ring
  have zero : z=0 := by by_contra! ne;exact free z a' b' c' (by omega) t.symm
  rw [zero,pow_zero] at t
  have e : U^a'=1 := Nat.eq_one_of_dvd_one
    ((dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans t.symm.dvd)
  have f : V^b'=1 := Nat.eq_one_of_dvd_one
    ((dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans t.symm.dvd)
  have g : W^c'=1 := Nat.eq_one_of_dvd_one ((dvd_mul_left _ _).trans t.symm.dvd)
  have ea := (Nat.pow_right_inj up).mp (e.trans (pow_zero _).symm)
  have eb := (Nat.pow_right_inj vp).mp (f.trans (pow_zero _).symm)
  have ec := (Nat.pow_right_inj wp).mp (g.trans (pow_zero _).symm)
  omega

/-- Equal products in the three quotients and s+1 have equal exponents. -/
theorem quotient_four_independent {x y s U V W : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (left : y=x*U) (mid : y+1=(x+1)*V) (right : y+2=(x+2)*W)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    {i j k l a b c d : ℕ}
    (h : U^i*V^j*W^k*(s+1)^l = U^a*V^b*W^c*(s+1)^d) :
    i=a ∧ j=b ∧ k=c ∧ l=d := by
  have up : 1<U := Nat.lt_of_mul_lt_mul_left (a:=x) (by rw [mul_one,←left];omega)
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  have wp : 1<W := Nat.lt_of_mul_lt_mul_left (a:=x+2) (by rw [mul_one,←right];omega)
  obtain ⟨uw,uv,wv⟩ := quotient_coprime hx lt same left mid right eq
  have free (n A B C : ℕ) (np : 0<n) : U^A*V^B*W^C ≠ (s+1)^n :=
    quotient_three_no_product hx lt same left mid right eq np
  rcases le_total d l with dl|dl
  · exact cancel_powers up vp wp (by omega) uw uv wv free dl h
  obtain ⟨q,r,t,u⟩ := cancel_powers up vp wp (by omega) uw uv wv free dl h.symm
  exact ⟨q.symm,r.symm,t.symm,u.symm⟩

#print axioms quotient_four_independent

end ErdosWoods.Three.Benelux.Shared
