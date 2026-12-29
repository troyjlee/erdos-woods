import Three.BeneluxLiftPell

/-!
# Balanced products of odd prime powers

When the Pell parameter m is a product of two odd prime powers within a
factor of two, one of those powers divides the smaller center. A square
quotient is therefore impossible by descent. The three remaining choices
of class must pass tests modulo eight and modulo m²+1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem split_two {p q V : ℕ} (hp : p.Prime) (vp : 0 < V)
    (supp : ∀ n : ℕ, n.Prime → n ∣ V → n=p ∨ n=q) :
    ∃ u v : ℕ, V=p^u*q^v := by
  have cd := Nat.coprime_ordCompl hp vp.ne'
  have cp := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd V p) vp
  have h {n : ℕ} (hn : n.Prime) (dn : n ∣ (V / p^V.factorization p)) : n=q := by
    rcases supp n hn (dn.trans (Nat.ordCompl_dvd V p)) with rfl|e
    · exact False.elim ((hp.coprime_iff_not_dvd.mp cd) dn)
    exact e
  exact ⟨V.factorization p,((V / p^V.factorization p)).primeFactorsList.length,
    (Nat.ordProj_mul_ordCompl_eq_self V p).symm.trans
      (congrArg (fun z => p^(V.factorization p)*z)
        (Nat.eq_prime_pow_of_unique_prime_dvd cp.ne' h))⟩

private theorem covered {X V k d : ℕ} (xpos : 0 < X)
    (sub : ∀ n : ℕ, n.Prime → n ∣ V → n ∣ X)
    (dk : d < 2*k) (hd : 2 ≤ d)
    (eq : V+(d*k)^2=(1+(d*k)^2)*X^2)
    (sq : ∃ z : ℕ, V=z^2) (dv : k^2 ∣ V) : V = X^4 := by
  have cost : d^2+2 ≤ 2*(d*k) := by
    have := Nat.mul_le_mul_left d (show d+1 ≤ 2*k by omega)
    nlinarith only [this,hd]
  have cp : (k^2).Coprime (1+(d*k)^2) := by
    rw [mul_pow,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,mul_comm (d^2),
      Nat.gcd_add_mul_left_left]; simp
  have dx : k ∣ X := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    apply cp.dvd_of_dvd_mul_left
    rw [←eq]
    exact dvd_add dv (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)
  have e : V+(d*k)^2=((d*k)^2+1)*X^2 := by rw [add_comm _ 1];exact eq
  exact centre_rigid_factor (by omega) (by omega) xpos cost e sub dx sq

private theorem choices {V p q u v : ℕ} (h : V=p^u*q^v)
    (ns : ¬∃ z : ℕ, V=z^2) :
    ∃ d z : ℕ, (d=p ∨ d=q ∨ d=p*q) ∧ V=d*z^2 := by
  rcases Nat.even_or_odd u with ⟨a,au⟩|⟨a,au⟩ <;>
    rcases Nat.even_or_odd v with ⟨b,bv⟩|⟨b,bv⟩
  · exfalso
    exact ns ⟨p^a*q^b,by rw [h,au,bv,pow_add,pow_add];ring⟩
  · exact ⟨q,p^a*q^b,.inr (.inl rfl),by rw [h,au,bv,pow_succ,pow_mul,pow_add];ring⟩
  · exact ⟨p,p^a*q^b,.inl rfl,by rw [h,au,bv,pow_succ,pow_mul,pow_add];ring⟩
  exact ⟨p*q,p^a*q^b,.inr (.inr rfl),by rw [h,au,bv,pow_succ,pow_succ q,pow_mul,pow_mul];ring⟩

private theorem mod8 {m X d z : ℕ} (odd : ¬2 ∣ m)
    (eq : d*z^2+m^2=(1+m^2)*X^2) : d%8=1 ∨ d%8=7 := by
  have test : ∀ a b c : Fin 8, (a.val*b.val^2+1)%8=2*c.val^2%8 → a.val=1 ∨ a.val=7 := by
    decide +kernel
  have small : m%8=1 ∨ m%8=3 ∨ m%8=5 ∨ m%8=7 := by omega
  have one : m^2 ≡ 1 [MOD 8] := by
    rw [Nat.ModEq,Nat.pow_mod]
    rcases small with h|h|h|h <;> rw [h]
  have val (t : ℕ) : t%8 ≡ t [MOD 8] := Nat.mod_mod _ _
  apply test ⟨d%8,Nat.mod_lt _ (by decide)⟩ ⟨z%8,Nat.mod_lt _ (by decide)⟩
    ⟨X%8,Nat.mod_lt _ (by decide)⟩
  have a := ((val d).mul ((val z).pow 2)).add one.symm
  rw [eq] at a
  exact a.trans ((one.add_left 1).mul ((val X).pow 2).symm)

set_option maxHeartbeats 700000 in
/-- A simultaneous residue obstruction when m consists of two odd
prime powers within a factor of two. -/
theorem balanced_period {x y s p q a b : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (hp : p.Prime) (hq : q.Prime) (op : p ≠ 2) (oq : q ≠ 2)
    (ha : 0 < a) (hb : 0 < b)
    (left : p^a < 2*q^b) (right : q^b < 2*p^a)
    (dec : s=2*(1+(p^a*q^b)^2)) :
    ∃ d z : ℕ, (d=p ∨ d=q ∨ d=p*q) ∧ (d%8=1 ∨ d%8=7) ∧
      d*z^2 ≡ 1 [MOD 1+(p^a*q^b)^2] := by
  have no := Dividing.center_seven hx lt same l m r
  obtain ⟨V,ev⟩ := m
  have sub (n : ℕ) (hn : n.Prime) (dn : n ∣ V) : n ∣ x+1 :=
    Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
      (hn.mem_primeFactors (show n ∣ y+1 by rw [ev]; exact dvd_mul_of_dvd_right dn _) (by omega)))
  have e : V+(p^a*q^b)^2 = (1+(p^a*q^b)^2)*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    rw [dec] at eq
    linarith only [eq,ev,Nat.sub_add_cancel lt.le]
  have base (n : ℕ) (hn : n.Prime) (dn : n ∣ V) : n=p ∨ n=q := by
    have div : n ∣ (p^a*q^b)^2 := by
      apply (Nat.dvd_add_iff_right dn).mpr
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_pow (sub n hn dn) (by decide)) _
    rcases hn.dvd_mul.mp (hn.dvd_of_dvd_pow div) with g|g
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hn hp).mp (hn.dvd_of_dvd_pow g))
    exact .inr ((Nat.prime_dvd_prime_iff_eq hn hq).mp (hn.dvd_of_dvd_pow g))
  have high : (p^a*q^b)^2 < V := by
    have h := Nat.mul_le_mul_left (1+(p^a*q^b)^2)
      (show 2 ≤ (x+1)^2 by nlinarith only [hx])
    omega
  obtain ⟨u,v,uv⟩ := split_two hp (by omega) base
  have ns : ¬∃ z : ℕ, V=z^2 := by
    intro sq
    apply no
    have rigid : V=(x+1)^4 := by
      by_cases pa : a*2 ≤ u
      · have h : (p^a)^2 ∣ V := by
          rw [uv,←pow_mul]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p pa) _
        rw [mul_comm (p^a) (q^b)] at e
        exact covered (by omega) sub right (one_lt_pow₀ hq.one_lt hb.ne') e sq h
      have qb : b*2 ≤ v := by
        by_contra! h
        apply high.not_ge
        rw [uv,mul_pow,←pow_mul,←pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (by omega))
          (Nat.pow_le_pow_right hq.pos h.le)
      have h : (q^b)^2 ∣ V := by
        rw [uv,←pow_mul]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow q qb) _
      exact covered (by omega) sub left (one_lt_pow₀ hp.one_lt ha.ne') e sq h
    rw [ev,rigid,←pow_succ']
    exact pow_dvd_pow _ (by decide)
  obtain ⟨d,z,dc,dz⟩ := choices uv ns
  have odd : ¬2 ∣ p^a*q^b := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with f|f
    · exact op ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow f)).symm
    exact oq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow f)).symm
  rw [dz] at e
  refine ⟨d,z,dc,mod8 odd e,?_⟩
  apply Nat.ModEq.add_right_cancel' ((p^a*q^b)^2)
  rw [e]
  simp [Nat.ModEq]

/-- For example, in this balanced range the individual classes p and q
can be eliminated modulo eight, and the product class pq modulo five.
This applies with p=3 and q=11 whenever a is odd. -/
theorem balanced_exclusion {x y s p q a b : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (hp : p.Prime) (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b)
    (left : p^a < 2*q^b) (right : q^b < 2*p^a)
    (pr : p%8=3 ∨ p%8=5) (qr : q%8=3 ∨ q%8=5)
    (pq : p*q%5=2 ∨ p*q%5=3) (five : 5 ∣ 1+(p^a*q^b)^2) :
    s ≠ 2*(1+(p^a*q^b)^2) := by
  intro dec
  obtain ⟨d,z,dc,mod8,hit⟩ := balanced_period hx lt same l m r eq
    hp hq (by omega) (by omega) ha hb left right dec
  have de : d=p*q := by omega
  rw [de] at hit
  have test : ∀ u v : Fin 5, (u.val=2 ∨ u.val=3) →
      ¬u.val*v.val^2 ≡ 1 [MOD 5] := by decide
  apply test ⟨p*q%5,Nat.mod_lt _ (by decide)⟩ ⟨z%5,Nat.mod_lt _ (by decide)⟩ pq
  exact ((show p*q%5 ≡ p*q [MOD 5] from Nat.mod_mod _ _).mul
    ((show z%5 ≡ z [MOD 5] from Nat.mod_mod _ _).pow 2)).trans (hit.of_dvd five)

#print axioms balanced_period
#print axioms balanced_exclusion
end ErdosWoods.Three.Benelux.Shared
