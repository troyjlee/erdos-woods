import Three.BeneluxQuotPure

/-!
# Three possible endpoint primes of even order

If every available endpoint prime has even order modulo s, a pure
endpoint quotient is a square. With three available primes, one
quotient is pure and all three primes must be used. This forces a
nonsquare center quotient which is 1 modulo each odd endpoint prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Shared

private theorem pure_square {A B a b s : ℕ} (ha : 1 < A) (hb : 1 < B)
    (cp : A.Coprime B) (res : A ≡ 1 [MOD s])
    (two : ∀ p : ℕ, p.Prime → p ∣ A*B → p=a ∨ p=b)
    (even : ∀ p : ℕ, p.Prime → p ∣ A*B → ∀ k : ℕ, p^k ≡ 1 [MOD s] → 2 ∣ k) :
    ∃ u : ℕ, A=u^2 := by
  obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd (show A≠1 by omega)
  obtain ⟨q,hq,qb⟩ := Nat.exists_prime_and_dvd (show B≠1 by omega)
  have sep (r : ℕ) (hr : r.Prime) (ra : r ∣ A) : r ≠ q := by
    rintro rfl
    exact hr.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd ra qb)
  have pure : A=p^A.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro r hr ra
    have := two p hp (dvd_mul_of_dvd_left pa B)
    have := two q hq (dvd_mul_of_dvd_right qb A)
    have := two r hr (dvd_mul_of_dvd_left ra B)
    have := sep p hp pa
    have := sep r hr ra
    omega
  obtain ⟨i,hi⟩ := even p hp (dvd_mul_of_dvd_left pa B) _ (pure ▸ res)
  exact ⟨p^i,by rw [pure,hi,mul_comm 2,pow_mul]⟩

private theorem all_used {U W s a b c : ℕ} (up : 1 < U) (wp : 1 < W)
    (cp : U.Coprime W) (u : U ≡ 1 [MOD s]) (w : W ≡ 1 [MOD s])
    (ns : ¬∃ z t : ℕ, U=z^2 ∧ W=t^2)
    (cover : ∀ p : ℕ, p.Prime → p ∣ U*W → p=a ∨ p=b ∨ p=c)
    (even : ∀ p : ℕ, p.Prime → p ∣ U*W → ∀ k : ℕ, p^k ≡ 1 [MOD s] → 2 ∣ k) :
    c ∣ U*W := by
  by_contra miss
  have two (p : ℕ) (hp : p.Prime) (d : p ∣ U*W) : p=a ∨ p=b := by
    rcases cover p hp d with l|r|rfl
    · exact .inl l
    · exact .inr r
    exact (miss d).elim
  obtain ⟨z,hz⟩ := pure_square up wp cp u two even
  rw [mul_comm U W] at two even
  obtain ⟨t,ht⟩ := pure_square wp up cp.symm w two even
  exact ns ⟨z,t,hz,ht⟩

theorem even_orders {x y s a b c : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s) (lo : 2<s) (odd : s%2=1)
    (pc : c.Prime)
    (cover : ∀ p : ℕ, p.Prime → p ∣ s+1 → p=a ∨ p=b ∨ p=c)
    (even : ∀ p : ℕ, p=a ∨ p=b ∨ p=c → ∀ k : ℕ, p^k ≡ 1 [MOD s] → 2 ∣ k) :
    ∃ d z : ℕ, 1<d ∧ Squarefree d ∧ d ∣ s-2 ∧
      2*d*z^2 ≡ 2 [MOD c] ∧ 2*d*z^2 ≡ 2 [MOD 8] := by
  obtain ⟨U,l⟩ := l
  obtain ⟨V,m⟩ := m
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,supp⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have e : 2*y=2*x+x*(x+1)*(x+2)*s := by omega
  have u : U ≡ 1 [MOD s] := by
    apply period_even (m:=x+1)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have w : W ≡ 1 [MOD s] := by
    apply period_even (m:=x)
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have v : 2*V=2+s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [e,m]
  have bases (p : ℕ) (hp : p.Prime) (h : p ∣ U*W) := cover p hp (supp p hp h).1
  have ns : ¬∃ z t : ℕ, U=z^2 ∧ W=t^2 := by
    rintro ⟨z,t,hz,ht⟩
    exact endpoint_no_squares hx lt same ⟨z,t,by rw [l,hz],by rw [r,ht]⟩
  have used := all_used up wp cp u w ns bases (fun p h d => even p (bases p h d))
  have cd : c ∣ x*(x+2) := by
    rcases pc.dvd_mul.mp used with h|h
    · apply dvd_mul_of_dvd_left
      exact Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
        (pc.mem_primeFactors (show c ∣ y by rw [l];exact dvd_mul_of_dvd_right h _) (by omega)))
    apply dvd_mul_of_dvd_right
    exact Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
      (pc.mem_primeFactors (show c ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right h _) (by omega)))
  have notsq (z : ℕ) (hz : V=z^2) : False := by
    obtain ⟨p,base,n,hu|hw⟩ := pure_endpoint up wp cp bases
    · obtain ⟨i,hi⟩ := even p base n (hu ▸ u)
      have t := Overlap.positions (by omega) lt same (i:=0) (j:=1) (by decide) (by decide)
      change ¬IsSquare (x*y*((x+1)*(y+1))) at t
      apply t
      refine ⟨x*p^i*((x+1)*z),?_⟩
      rw [m,l,hu,hz,hi,mul_comm 2,pow_mul]
      ring
    obtain ⟨i,hi⟩ := even p base n (hw ▸ w)
    have t := Overlap.positions (by omega) lt same (i:=1) (j:=2) (by decide) (by decide)
    apply t
    refine ⟨(x+1)*z*((x+2)*p^i),?_⟩
    rw [m,r,hw,hz,hi,mul_comm 2,pow_mul]
    ring
  obtain ⟨z,d,hd,sq⟩ := exists_sq_mul_squarefree V
  have dd : d ∣ s-2 := by
    rw [←Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff (by omega : s-2≠0)]
    intro p hp
    have pd : p ∣ V := hd ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (z^2)
    have pr := Nat.prime_of_mem_primeFactors hp
    have px : p ∣ x+1 := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (pr.mem_primeFactors (show p ∣ y+1 by rw [m];exact dvd_mul_of_dvd_right pd _) (by omega)))
    apply pr.mem_primeFactors _ (by omega)
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pd 2)).mpr
    rw [show 2*V+(s-2)=s*(x+1)^2 by linarith only [v,Nat.sub_add_cancel lo.le]]
    exact dvd_mul_of_dvd_right (dvd_pow px (by decide)) _
  have d1 : 1 < d := by
    have h : 0 < d := Nat.pos_of_dvd_of_pos dd (by omega)
    by_contra! f
    exact notsq z (by rw [← hd,show d=1 by omega,mul_one])
  have dx : 2 ∣ x := by
    have t : 2 ∣ s*(x*(x+2)) := by omega
    rcases Nat.prime_two.dvd_mul.mp t with h|h
    · omega
    rcases Nat.prime_two.dvd_mul.mp h with h|h <;> omega
  have d8 : 8 ∣ x*(x+2) := by
    rcases (show 4 ∣ x ∨ 4 ∣ x+2 by omega) with h|h
    · exact Nat.mul_dvd_mul h (show 2 ∣ x+2 by omega)
    exact Nat.mul_dvd_mul dx h
  have res (q : ℕ) (h : q ∣ x*(x+2)) : 2*d*z^2 ≡ 2 [MOD q] := by
    rw [mul_assoc,mul_comm d,hd,v]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h s)).add_left 2
  exact ⟨d,z,d1,sq,dd,res c cd,res 8 d8⟩

private theorem fail : ∀ d : Fin 1128,
    1<d.val → d.val ∣ 1127 → ¬49 ∣ d.val →
    (∀ z : Fin 8, (2*d.val*z.val^2)%8 ≠ 2%8) ∨
    (∀ z : Fin 113, (2*d.val*z.val^2)%113 ≠ 2%113) := by
  decide +kernel

private theorem no_residue {d z q : ℕ} (pos : 0 < q)
    (no : ∀ i : Fin q, (2*d*i.val^2)%q ≠ 2%q) (h : 2*d*z^2 ≡ 2 [MOD q]) : False := by
  apply no ⟨z%q,Nat.mod_lt _ pos⟩
  change (2*d*(z%q)^2)%q = 2%q
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact h

theorem eleven_twenty_nine {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*1129) : False := by
  have cover (p : ℕ) (hp : p.Prime) (dv : p ∣ 1129+1) : p=2 ∨ p=5 ∨ p=113 := by
    rcases hp.dvd_mul.mp (show p ∣ 2*(5*113) from dv) with h|h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    exact .inr ((hp.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp)
  have cert (p : ℕ) (base : p=2 ∨ p=5 ∨ p=113) : ∀ n : ℕ, p^n ≡ 1 [MOD 1129] → 2 ∣ n := by
    rcases base with rfl|rfl|rfl
    · exact period_certificate 282 (by decide) (by decide +kernel)
    · exact period_certificate 141 (by decide) (by decide +kernel)
    exact period_certificate 282 (by decide) (by decide +kernel)
  obtain ⟨d,z,lo,sq,dv,res,r8⟩ :=
    even_orders hx lt same l m r eq (by decide) (by decide) (by decide) cover cert
  have cap : d ≤ 1127 := Nat.le_of_dvd (by decide) dv
  have no : ¬49 ∣ d := fun h => (by decide : ¬IsUnit (7:ℕ)) (sq 7 h)
  rcases fail ⟨d,by omega⟩ lo dv no with h|h
  · exact no_residue (by decide : 0<8) h r8
  exact no_residue (by decide : 0<113) h res

#print axioms even_orders
#print axioms eleven_twenty_nine
end ErdosWoods.Three.Benelux.Shared
