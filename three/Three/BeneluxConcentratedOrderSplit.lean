import Three.BeneluxConcentratedOrder

/-!
# Descent of the endpoint factors

If V=w^(q^a) with q prime and q not dividing w−1, split each
endpoint into a divisor of w−1 and a complementary product of primes
congruent to 1 modulo q. For q>w the first two divisors differ by
exactly two. Both endpoint quotients must use primes from those divisors.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

open private order_or_congruent prod_one from Three.BeneluxConcentratedOrder

private theorem factor_period {w : ℕ} (hw : 1<w) (n : ℕ) :
    ∃ t : ℕ, w^n = (w-1)*t+1 ∧ t ≡ n [MOD w-1] := by
  induction n with
  | zero => exact ⟨0,by simp,Nat.ModEq.refl _⟩
  | succ n ih =>
    obtain ⟨t,e,r⟩ := ih
    have u : w ≡ 1 [MOD w-1] := ((Nat.modEq_iff_dvd' hw.le).mpr (dvd_refl _)).symm
    refine ⟨w*t+1,?_,by simpa only [one_mul] using (u.mul r).add_right 1⟩
    rw [pow_succ,e]
    have h : w-1+1=w := by omega
    nlinarith only [h]

private theorem old_factors {w q a z : ℕ} (hw : 1<w) (pq : q.Prime)
    (away : ¬q∣w-1) (hz : 0<z) (period : w^(q^a) ≡ 1 [MOD z]) :
    ∃ d t, d ∣ w-1 ∧ z=d*t ∧ z ≡ d [MOD q] ∧
      ∀ r : ℕ, r.Prime → r ∣ t → r ≡ 1 [MOD q] := by
  obtain ⟨f,eq,res⟩ := factor_period hw (q^a)
  have dz := (Nat.modEq_iff_dvd' (show 1≤w^(q^a) by rw [eq];omega)).mp period.symm
  rw [eq,Nat.add_sub_cancel] at dz
  obtain ⟨d,t,dd,dt,de⟩ := Nat.dvd_mul.mp dz
  have ord (r : ℕ) (pr : r.Prime) (hr : r ∣ t) : r ≡ 1 [MOD q] := by
    have dr : r ∣ z := de ▸ dvd_mul_of_dvd_right hr d
    rcases order_or_congruent pr pq (period.of_dvd dr) with one|yes
    · have rw1 := (Nat.modEq_iff_dvd' hw.le).mp one.symm
      have rq := pr.dvd_of_dvd_pow ((res.dvd_iff rw1).mp (hr.trans dt))
      exact False.elim (away (((Nat.prime_dvd_prime_iff_eq pr pq).mp rq) ▸ rw1))
    exact yes
  refine ⟨d,t,dd,de.symm,?_,ord⟩
  have pt : 0<t := Nat.pos_of_mul_pos_left (de.symm ▸ hz : 0<d*t)
  simpa only [de,mul_one] using (prod_one pt ord).mul_left d

private theorem old_used {q d t x y : ℕ} (hy : 0<y)
    (eq : x=d*t) (fresh : ∀ r : ℕ, r.Prime → r ∣ t → r ≡ 1 [MOD q])
    (dv : x∣y) (same : x.primeFactors=y.primeFactors) (diff : ¬y ≡ x [MOD q]) :
    ∃ r : ℕ, r.Prime ∧ r ∣ d ∧ r ∣ y/x ∧ ¬r ≡ 1 [MOD q] := by
  have form := Nat.mul_div_cancel' dv
  by_contra! h
  apply diff
  have per : y/x ≡ 1 [MOD q] := by
    have hu : 0<y/x := Nat.pos_of_mul_pos_left (form.symm ▸ hy : 0<x*(y/x))
    apply prod_one hu
    intro r pr hr
    have dy : r ∣ y := by simpa only [form] using dvd_mul_of_dvd_right hr x
    have dx := Nat.dvd_of_mem_primeFactors (same.symm.subset (pr.mem_primeFactors dy hy.ne'))
    rw [eq] at dx
    rcases pr.dvd_mul.mp dx with rd|rt
    · exact h r pr rd hr
    exact fresh r pr rt
  simpa only [form,mul_one] using per.mul_left x

/-- A prime exceeding the unpowered base forces consecutive old
factors and two nontrivial old primes in the endpoint quotients. -/
theorem order_descent {x y w q a : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*w^(q^a))
    (hw : 1<w) (pq : q.Prime) (big : w<q) :
    ∃ d : ℕ, 3≤d ∧ d∣w-1 ∧ d+2∣w-1 ∧ d∣x ∧ d+2∣x+2 ∧ x ≡ d [MOD q] ∧
      (∃ u : ℕ, u.Prime ∧ u∣d ∧ u∣y/x) ∧
      (∃ v : ℕ, v.Prime ∧ v∣d+2 ∧ v∣(y+2)/(x+2)) := by
  have away : ¬q∣w-1 := fun h => (Nat.le_of_dvd (by omega : 0<w-1) h).not_gt (by omega)
  obtain ⟨per₁,per₂⟩ := quotient_orders l r form
  obtain ⟨d,t,dw,df,rd,fr⟩ := old_factors hw pq away hx per₁
  obtain ⟨e,m,ew,ef,re,gr⟩ := old_factors hw pq away (by omega) per₂
  have ld : d≤w-1 := Nat.le_of_dvd (by omega) dw
  have le : e≤w-1 := Nat.le_of_dvd (by omega) ew
  have pe : 0<e := Nat.pos_of_mul_pos_right (ef ▸ (show 0<x+2 by omega))
  have ee : d+2=e := by
    have mod := (rd.add_right 2).symm.trans re
    by_cases h : d+2<q
    · exact mod.eq_of_lt_of_lt h (by omega)
    rw [show d+2=q by omega,Nat.ModEq,Nat.mod_self,Nat.mod_eq_of_lt (by omega : e<q)] at mod
    omega
  subst e
  have diff : ¬ y ≡ x [MOD q] := by
    intro h
    have mod := h.add_right 1
    rw [form] at mod
    have co : q.Coprime (x+1) := by
      apply pq.coprime_iff_not_dvd.mpr
      intro dv
      exact (Nat.le_of_dvd (by omega : 0<d+1) (((rd.add_right 1).dvd_iff
        (dvd_refl q)).mp dv)).not_gt (by omega)
    have one : w^(q^a) ≡ 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one
      (by simpa only [mul_one] using mod)
    rcases order_or_congruent pq pq one with old|fresh
    · exact away ((Nat.modEq_iff_dvd' hw.le).mp old.symm)
    rw [Nat.ModEq,Nat.mod_self,Nat.mod_eq_of_lt pq.one_lt] at fresh
    contradiction
  obtain ⟨u,pu,ud,uy,_⟩ := old_used (hx.trans lt) df fr l (same 0 (by decide)) diff
  obtain ⟨v,pv,ve,vy,_⟩ := old_used (by omega) ef gr r (same 2 (by decide))
    (fun h => diff (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) h))
  have pd : 0<d := Nat.pos_of_mul_pos_right (df ▸ hx)
  refine ⟨d,?_,dw,ew,⟨t,df⟩,⟨m,ef⟩,rd,⟨u,pu,ud,uy⟩,⟨v,pv,ve,vy⟩⟩
  have u0 := Nat.le_of_dvd pd ud
  have u1 := pu.two_le
  by_contra! low
  have ud2 : u=2 := by omega
  have vd2 : v=2 := (Nat.prime_dvd_prime_iff_eq pv Nat.prime_two).mp
    (pv.dvd_of_dvd_pow (show v∣2^2 by rwa [show (2:ℕ)^2=d+2 by omega]))
  subst u v
  have fy : 4∣y := by
    rw [←Nat.mul_div_cancel' l]
    exact Nat.mul_dvd_mul (ud.trans ⟨t,df⟩) uy
  have gy : 4∣y+2 := by
    rw [←Nat.mul_div_cancel' r]
    exact Nat.mul_dvd_mul (ve.trans ⟨m,ef⟩) vy
  omega

/-- A centre quotient p^(q^a) for q prime larger than p requires
p ≥ 31. The only candidate p below 31 with two consecutive old
divisors above 2 is p=13, which gives the wrong residue modulo 8. -/
theorem large_exponent_prime {x y p q a : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*p^(q^a))
    (hp : p.Prime) (hq : q.Prime) (big : p<q) : 31≤p := by
  obtain ⟨d,lo,dw,ew,dx,_⟩ := order_descent hx lt same l r form hp.one_lt hq big
  by_contra! small
  have dd := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) dw
  have check : ∀ i j : Fin 31, i.val.Prime → 3≤j.val →
      j.val∣i.val-1 → j.val+2∣i.val-1 → i.val=13 ∧ j.val=4 := by decide +kernel
  obtain ⟨p13,d4⟩ := check ⟨p,small⟩ ⟨d,by omega⟩ hp lo dw ew
  change p=13 at p13
  change d=4 at d4
  rw [d4] at dx
  have oq : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have res := odd_quotient_residue hx lt same l r form hp oq.pow (Nat.odd_iff.mpr (by omega))
  omega

#print axioms order_descent
#print axioms large_exponent_prime
end ErdosWoods.Three.Benelux.Shared
