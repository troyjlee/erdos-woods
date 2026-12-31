import Three.BeneluxConcentratedOrderMersenne

/-!
# Prime-power predecessor of a base

For a quotient w^(q^a), assume w−1 is a power of a prime t. Either
q=t=3 or q divides the smaller centre and is a prime divisor of
t^b+1 for some positive b no larger than the predecessor exponent.
For a base 2^j+1 this forces q=3.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

open private divisor_one from Three.BeneluxConcentratedOrder
open private old_factors old_used from Three.BeneluxConcentratedOrderSplit

private theorem shared_old {x y t w q a j : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*w^(q^a))
    (hw : 1<w) (fact : w-1=t^j) (pt : t.Prime) (hq : q.Prime)
    (away : ¬q∣w-1) : q ∣ x+1 := by
  by_contra bad
  have diff : ¬ y ≡ x [MOD q] := by
    intro h
    have mod := h.add_right 1
    rw [form] at mod
    have one : w^(q^a) ≡ 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime
      (hq.coprime_iff_not_dvd.mpr bad).gcd_eq_one (by simpa only [mul_one] using mod)
    have unit := divisor_one hq.pos hw.le hq (hq.coprime_iff_not_dvd.mpr away) one
    rw [Nat.ModEq,Nat.mod_self,Nat.mod_eq_of_lt hq.one_lt] at unit
    contradiction
  have both {x y : ℕ} (hx : 0<x) (hy : 0<y) (dv : x∣y)
      (same : x.primeFactors=y.primeFactors) (diff : ¬y ≡ x [MOD q])
      (period : w^(q^a) ≡ 1 [MOD x]) : t^2∣y := by
    obtain ⟨d,u,dw,df,_,fr⟩ := old_factors hw hq away hx period
    obtain ⟨z,pz,zd,zy,_⟩ := old_used hy df fr dv same diff
    rw [fact] at dw
    have e := (Nat.prime_dvd_prime_iff_eq pz pt).mp (pz.dvd_of_dvd_pow (zd.trans dw))
    subst z
    rw [←Nat.mul_div_cancel' dv,pow_two]
    exact Nat.mul_dvd_mul (zd.trans ⟨u,df⟩) zy
  obtain ⟨h₀,h₂⟩ := quotient_orders l r form
  have dy := both hx (hx.trans lt) l (same 0 (by decide)) diff h₀
  have dy₂ := both (by omega) (by omega) r (same 2 (by decide))
    (fun h => diff (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) h)) h₂
  have two : t^2∣2 := (Nat.dvd_add_iff_right dy).mpr dy₂
  have := Nat.le_of_dvd (by decide : 0<2) two
  have := Nat.pow_le_pow_left pt.two_le 2
  omega

/-- A quotient whose base minus one is a power of t forces the
exponent prime to be 3 or a divisor of the smaller centre with
an explicit order obstruction at t. -/
theorem prime_power_predecessor {x y w q a t j : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*w^(q^a))
    (fact : w=t^j+1) (pt : t.Prime) (hq : q.Prime) (oddq : Odd q) :
    (q=3 ∧ t=3 ∧ 3∣x+2) ∨
    (q ∣ x+1 ∧ ∃ b : ℕ, 1≤b ∧ b≤j ∧ t^b∣x ∧ q∣t^b+1) := by
  have pow := Nat.pow_pos (n:=j) pt.pos
  have hw : 1<w := by omega
  have eq : w-1=t^j := by omega
  have q3 : 3≤q := by have := hq.two_le; rw [Nat.odd_iff] at oddq; omega
  obtain ⟨per₁,per₂⟩ := quotient_orders l r form
  by_cases hit : q∣w-1
  · left
    rw [eq] at hit
    have qt := (Nat.prime_dvd_prime_iff_eq hq pt).mp (hq.dvd_of_dvd_pow hit)
    subst t
    have fresh (n : ℕ) (pn : 0<n) (per : w^(q^a) ≡ 1 [MOD n]) :
        n ≡ 0 [MOD q] ∨ n ≡ 1 [MOD q] := by
      by_cases d : q ∣ n
      · exact .inl (Nat.modEq_zero_iff_dvd.mpr d)
      exact .inr (divisor_one pn hw.le hq
        (by rw [eq];exact ((hq.coprime_iff_not_dvd.mpr d).symm.pow_right _)) per)
    have e := fresh _ hx per₁
    have f := fresh _ (by omega : 0<x+2) per₂
    have left : x ≡ 1 [MOD q] := by
      rcases e with e|e
      · rcases f with f|f <;>
          have := ((e.add_right 2).symm.trans f).eq_of_lt_of_lt (by omega) (by omega) <;>
          contradiction
      exact e
    have g := left.add_right 2
    have cut : q=3 := by
      by_contra ne
      rcases f with f|f <;>
        have := (g.symm.trans f).eq_of_lt_of_lt (by omega) (by omega) <;> contradiction
    rw [cut] at g
    exact ⟨cut,cut,Nat.modEq_zero_iff_dvd.mp g⟩
  right
  have dx := shared_old hx lt same l r form hw eq pt hq hit
  obtain ⟨d,_,dw,df,res,_⟩ := old_factors hw hq hit hx per₁
  have dq := ((res.add_right 1).dvd_iff (dvd_refl q)).mp dx
  rw [eq] at dw
  obtain ⟨b,bj,rfl⟩ := (Nat.dvd_prime_pow pt).mp dw
  refine ⟨dx,b,?_,bj,⟨_,df⟩,dq⟩
  by_contra! low
  rw [show b=0 by omega,pow_zero] at dq
  have := Nat.le_of_dvd (by decide : 0<1+1) dq
  omega

/-- At every base one above a power of two (including Fermat primes),
the only possible odd prime in a prime-power exponent is 3. -/
theorem fermat_order {x y w q a j : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*w^(q^a))
    (base : w=2^j+1) (hq : q.Prime) (oddq : Odd q) :
    q=3 ∧ 3∣x+1 ∧ x%4=2 := by
  obtain bad|⟨dx,b,bp,_,bx,bq⟩ :=
    prime_power_predecessor hx lt same l r form base Nat.prime_two hq oddq
  · omega
  have q3 : 3≤q := by have := hq.two_le; rw [Nat.odd_iff] at oddq; omega
  have ex : 2∣x := dvd_trans (dvd_pow_self _ (by omega : b≠0)) bx
  have e2 : ¬4∣x := by
    intro four
    have hw : 1<w := by rw [base];exact Nat.lt_add_of_pos_left (by positivity)
    have eq : w-1=2^j := by omega
    have hit : ¬q ∣ w-1 := by
      rw [eq]
      intro hit
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hit)
      omega
    obtain ⟨d,u,dw,df,rd,fr⟩ := old_factors hw hq hit (by omega) (quotient_orders l r form).2
    rw [eq] at dw
    obtain ⟨c,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dw
    have cu : c≤1 := by
      by_contra! bad
      have : 4∣x+2 := dvd_trans (show 4∣2^c from pow_dvd_pow _ bad) ⟨u,df⟩
      omega
    have f : 2^c ≡ 1 [MOD q] := rd.symm.trans
      ((Nat.modEq_zero_iff_dvd.mpr dx).add_right 1)
    have ce : 2^c=1 := f.eq_of_lt_of_lt
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) cu) (by omega)) hq.one_lt
    rw [ce,one_mul] at df
    have impossible := fr 2 Nat.prime_two (by omega)
    exact (by decide : (2:ℕ)≠1) (impossible.eq_of_lt_of_lt (by omega) hq.one_lt)
  have one : b=1 := by
    by_contra bad
    exact e2 ((show 4∣2^b from pow_dvd_pow _ (by omega : 2≤b)).trans bx)
  rw [one,pow_one] at bq
  have := Nat.le_of_dvd (by decide : 0<2+1) bq
  have qe : q=3 := by omega
  rw [qe] at dx
  exact ⟨qe,dx,by omega⟩

#print axioms prime_power_predecessor
#print axioms fermat_order
end ErdosWoods.Three.Benelux.Shared
