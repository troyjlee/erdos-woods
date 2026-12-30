import Three.BeneluxSignPure

/-!
# A sign obstruction for the middle multiplier

When an endpoint is divisible by 3 and s is 1 modulo 3, the corresponding
quotient A is 2 modulo 3. At each prime of A, the integer s−2 agrees
with −3. If A is 1 modulo 8, reciprocity detects an odd prime of odd
multiplicity in s−2 absent from the middle term.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open scoped NumberTheorySymbols

private theorem centre_sign {x s A : ℕ} (hs : 2 < s)
    (h8 : A%8=1) (h3 : A%3=2)
    (supp : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ s+1)
    (form : x+1 ∣ 2*A-2) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ s-2 ∧ Odd ((s-2).factorization q) ∧
      J((A:ℤ) | q) = -1 ∧ ¬q ∣ x+1 := by
  have ov : A%2 = 1 := by omega
  have j3 : J(-3 | A) = -1 := by
    have z := jacobiSym.quadratic_reciprocity_if ov (by decide : 3%2=1)
    have r := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr
      (show A ≡ 2 [MOD 3] from h3))
    rw [Nat.cast_ofNat,jacobiSym.at_two (by decide : Odd 3),ZMod.χ₈_nat_eq_if_mod_eight] at r
    rw [ite_eq_right (by omega),Nat.cast_ofNat] at z
    rw [jacobiSym.neg 3 (Nat.odd_iff.mpr ov),ZMod.χ₄_nat_eq_if_mod_four,
      ite_eq_right (by omega),ite_eq_left (by omega),one_mul,z,r]
    decide
  have n : J(((s-2 : ℕ):ℤ) | A) = -1 := by
    have expand (z : ℤ) : J(z | A) = (A.primeFactorsList.map fun p => J(z | p)).prod := by
      have t := jacobiSym.list_prod_right (a:=z) (l:=A.primeFactorsList)
        (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero)
      rwa [Nat.prod_primeFactorsList (by omega : A ≠ 0)] at t
    rw [←j3,expand,expand]
    congr 1
    apply List.map_congr_left
    intro p hp
    have dv := supp p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactors (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp))
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [show -3 - ((s-2 : ℕ):ℤ) = -((s+1 : ℕ):ℤ) by omega]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr dv)
  rw [Nat.prod_primeFactors_pow_factorization (by omega : s-2 ≠ 0)] at n
  obtain ⟨q,hq,oq,sg⟩ := negative_factor _ _ n
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have ne : q ≠ 2 := by
    rintro rfl
    rw [Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr ov),
      ZMod.χ₈_nat_eq_if_mod_eight] at sg
    split_ifs at sg;omega
  have neg : J((A:ℤ) | q) = -1 := by
    have r := jacobiSym.quadratic_reciprocity_if ov (pr.eq_two_or_odd.resolve_left ne)
    rw [ite_eq_right (by omega),sg] at r
    exact r.symm
  refine ⟨q,pr,ne,dv,oq,neg,?_⟩
  intro bad
  have v : A ≡ 1 [MOD q] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (pr.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq
        pr Nat.prime_two).mp h))).gcd_eq_one
    rw [mul_one]
    exact (Nat.modEq_iff_dvd' (by omega : 2 ≤ 2*A) |>.mpr (bad.trans form)).symm
  have one := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr v)
  rw [neg,Nat.cast_one,jacobiSym.one_left] at one
  contradiction

/-- An odd factor of the middle multiplier is not used by the middle entry.
The centre need not divide its partner for this conclusion. -/
theorem unused_centre {x y s : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (ev : x%2=1 ∨ 8 ∣ s) (ctr : ¬3 ∣ x+1) (res : s%3=1) (hs : 2 < s) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ s-2 ∧ Odd ((s-2).factorization q) ∧ ¬q ∣ x+1 := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨_,_,_,supp⟩ := endpoint_support hx lt (same 0 (by decide)).symm.subset
    (same 2 (by decide)).symm.subset l r eq
  have e : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  have u : 2*U=2+s*(x+1)*(x+2) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [e,l]
  have w : 2*W=2+s*(x+1)*x := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [e,r]
  have mod8 : U%8=1 ∧ W%8=1 := by
    rcases ev with odd|dv
    · have align := triple_mod_eight hx (hx.trans lt) same
      constructor
      · change U ≡ 1 [MOD 8]
        apply Nat.ModEq.cancel_left_of_coprime
          ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).symm.pow_left 3).gcd_eq_one
        rw [←l,mul_one,Nat.ModEq];omega
      change W ≡ 1 [MOD 8]
      apply Nat.ModEq.cancel_left_of_coprime
        ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr
          (show (x+2)%2=1 by omega))).symm.pow_left 3).gcd_eq_one
      rw [←r,mul_one,Nat.ModEq];omega
    exact ⟨(period_even (m:=x+1) (U:=U) (s:=s) (by linarith only [u])).of_dvd dv,
      (period_even (m:=x) (U:=W) (s:=s) (by linarith only [w])).of_dvd dv⟩
  have h : s ≡ 1 [MOD 3] := res
  rcases (show x≡0 [MOD 3] ∨ x≡1 [MOD 3] by simp only [Nat.ModEq];omega) with z|z
  · have t := (h.mul (z.add_right 1)).mul (z.add_right 2)
    have t' : 2*U ≡ 4 [MOD 3] := by rw [u];exact t.add_left 2
    rw [Nat.ModEq] at t'
    obtain ⟨q,p,b,c,d,_,g⟩ := centre_sign (x:=x) hs mod8.1 (by omega)
      (fun p hp dp => (supp p hp (dvd_mul_of_dvd_left dp _)).1)
      (by rw [u,Nat.add_sub_cancel_left];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    exact ⟨q,p,b,c,d,g⟩
  have t := (h.mul (z.add_right 1)).mul z
  have t' : 2*W ≡ 4 [MOD 3] := by rw [w];exact t.add_left 2
  rw [Nat.ModEq] at t'
  obtain ⟨q,p,b,c,d,_,g⟩ := centre_sign (x:=x) hs mod8.2 (by omega)
    (fun p hp dp => (supp p hp (dvd_mul_of_dvd_right dp _)).1)
    (by rw [w,Nat.add_sub_cancel_left];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  exact ⟨q,p,b,c,d,g⟩

/-- If the multiplier has the form 2(1+m²) with m not divisible by 3,
an odd starting point forces the multiple of three to be in the middle. -/
theorem centre_of_square {x y m : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*(2*(1+m^2)))
    (odd : x%2=1) (hm : ¬3 ∣ m) : 3 ∣ x+1 := by
  by_contra ctr
  have mp : 0 < m^2 := by exact pow_pos (by omega) _
  have res : 2*(1+m^2)%3=1 := by
    rw [Nat.mul_mod,Nat.add_mod,Nat.pow_mod]
    rcases (show m%3=1 ∨ m%3=2 by omega) with h|h <;> rw [h]
  obtain ⟨q,p,ne,_,oq,_⟩ := unused_centre hx lt same l r eq (.inl odd) ctr res (by omega)
  have nd : ¬q ∣ 2 := fun h => ne ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).mp h)
  rw [show 2*(1+m^2)-2 = 2*m^2 by omega,
    Nat.factorization_mul (by decide : 2 ≠ 0) mp.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at oq
  rcases oq with ⟨k,h⟩
  omega

/-- For s equal to 16 modulo 24, at least one odd prime appearing
to odd multiplicity in a multiplier is absent from the corresponding
support. There is no restriction on x modulo 2 or modulo 3. -/
theorem unused_either {x y s : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (res : s%24=16) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      ((q ∣ s+1 ∧ Odd ((s+1).factorization q) ∧ ¬q ∣ x*(x+2)) ∨
       (q ∣ s-2 ∧ Odd ((s-2).factorization q) ∧ ¬q ∣ x+1)) := by
  by_cases ctr : 3 ∣ x+1
  · obtain ⟨V,m⟩ := m
    obtain ⟨q,hq,ne,d,o,_,miss⟩ :=
      unused_prime hx lt same l m r eq (.inr (by omega)) ctr (by omega)
    exact ⟨q,hq,ne,.inl ⟨d,o,miss⟩⟩
  obtain ⟨q,hq,ne,d,o,miss⟩ :=
    unused_centre hx lt same l r eq (.inr (by omega)) ctr (by omega) (by omega)
  exact ⟨q,hq,ne,.inr ⟨d,o,miss⟩⟩

#print axioms unused_either
#print axioms unused_centre
#print axioms centre_of_square

end ErdosWoods.Three.Benelux.Shared
