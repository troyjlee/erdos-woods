import Three.BeneluxTripleParity

/-!
# Orders in a prime-power centre quotient

Both endpoints of the smaller triple divide the centre quotient minus
one. For a prime-power exponent q^a the multiplicative order at any
endpoint prime is either one or a multiple of q. At an even centre a
base of the form 1 + 2^d rules out order one, making both endpoints
one modulo q, which is impossible for odd q.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem quotient_orders {x y V : ℕ} (l : x ∣ y) (r : x+2 ∣ y+2)
    (form : y+1=(x+1)*V) :
    V ≡ 1 [MOD x] ∧ V ≡ 1 [MOD x+2] := by
  have left : x ∣ x*V := dvd_mul_right x V
  have right : x+2 ∣ (x+2)*V := dvd_mul_right (x+2) V
  have a : x*V + V = y+1 := by linarith only [form]
  have b : (x+2)*V + 1 = y+2+V := by linarith only [form]
  have f := congrArg (fun n => n%x) a
  have g := congrArg (fun n => n%(x+2)) b
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd left, zero_add,
      Nat.mod_mod, Nat.add_mod y, Nat.mod_eq_zero_of_dvd l, zero_add, Nat.mod_mod] at f
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd right, zero_add,
      Nat.mod_mod, Nat.add_mod (y+2), Nat.mod_eq_zero_of_dvd r, zero_add, Nat.mod_mod] at g
  exact ⟨f,g.symm⟩

private theorem unit_square {p : ℕ} (odd : p%2=1) : p^2 ≡ 1 [MOD 8] := by
  rw [Nat.ModEq,Nat.pow_mod]
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h | h | h | h <;>
    rw [h]

/-- An odd-power quotient at an odd centre has base one modulo eight. -/
theorem odd_quotient_residue {x y p k : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2) (form : y+1=(x+1)*p^k)
    (hp : p.Prime) (odd : Odd k) (xodd : Odd (x+1)) : p%8=1 := by
  have aligned : x%8=y%8 := by
    rcases triple_mod_eight hx (hx.trans lt) same with eq|bad|bad
    · exact eq
    · have : 8∣y := dvd_trans (show 8∣x by omega) l
      omega
    have : 8∣y+2 := dvd_trans (show 8∣x+2 by omega) r
    omega
  have pk : p^k ≡ 1 [MOD 8] := by
    apply Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_two_right.mpr xodd).symm.pow_left 3).gcd_eq_one
    rw [← form,mul_one,Nat.ModEq]
    omega
  obtain ⟨m,hm⟩ := odd
  have op : p%2=1 := by
    rcases hp.eq_two_or_odd with rfl|h
    · have : 2 ∣ 2^k := dvd_pow_self _ (by omega)
      rw [Nat.ModEq] at pk
      omega
    exact h
  have one := ((unit_square op).pow m).mul_right p
  rw [←pow_mul, ←pow_succ, ←hm,one_pow,one_mul] at one
  exact one.symm.trans pk

private theorem order_or_congruent {r w q a : ℕ} (pr : r.Prime) (pq : q.Prime)
    (per : w^(q^a) ≡ 1 [MOD r]) :
    w ≡ 1 [MOD r] ∨ r ≡ 1 [MOD q] := by
  let _ : Fact r.Prime := ⟨pr⟩
  have eq : (w : ZMod r)^(q^a)=1 := by
    rw [←Nat.cast_pow, ←Nat.cast_one (R:=ZMod r)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr per
  have nz : (w : ZMod r)≠0 := by
    intro bad
    rw [bad,zero_pow (pow_ne_zero _ pq.ne_zero)] at eq
    exact zero_ne_one eq
  obtain ⟨d,_,e⟩ := (Nat.dvd_prime_pow pq).mp (orderOf_dvd_iff_pow_eq_one.mpr eq)
  by_cases z : d=0
  · left
    have h : (w : ZMod r) = 1 := by
      have t := pow_orderOf_eq_one (w : ZMod r)
      rwa [e,z,pow_zero,pow_one] at t
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
  right
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' pr.one_le).mpr
  have dvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [e] at dvd
  exact (dvd_pow_self q z).trans dvd

private theorem prod_one {n q : ℕ} (hn : 0<n)
    (f : ∀ r : ℕ, r.Prime → r ∣ n → r ≡ 1 [MOD q]) : n ≡ 1 [MOD q] := by
  have aux (L : List ℕ) (h : ∀ r ∈ L, r ≡ 1 [MOD q]) : L.prod ≡ 1 [MOD q] := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simpa using (h a (by simp)).mul (ih fun r hr => h r (by simp [hr]))
  simpa only [Nat.prod_primeFactorsList hn.ne'] using aux n.primeFactorsList
    fun r hr => f r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)

private theorem divisor_one {n w q a : ℕ} (hn : 0<n) (hw : 1≤w) (pq : q.Prime)
    (cop : n.Coprime (w-1)) (per : w^(q^a) ≡ 1 [MOD n]) :
    n ≡ 1 [MOD q] := by
  apply prod_one hn
  intro r hr dr
  rcases order_or_congruent hr pq (per.of_dvd dr) with one|e
  · exact False.elim (hr.not_dvd_one (cop.gcd_eq_one ▸
      Nat.dvd_gcd dr ((Nat.modEq_iff_dvd' hw).mp one.symm)))
  exact e

/-- For a base one greater than a power of two and an even centre,
an odd prime power cannot be the exponent of the centre quotient. -/
theorem no_dyadic_order {x y p q a b : ℕ} (hx : 0<x) (l : x∣y) (r : x+2∣y+2)
    (form : y+1=(x+1)*p^(q^a)) (base : p=2^b+1) (hq : q.Prime)
    (oddq : Odd q) (even : 2∣x+1) : False := by
  obtain ⟨u,v⟩ := quotient_orders l r form
  have c (n : ℕ) (hn : n%2=1) : n.Coprime (p-1) := by
    rw [base,Nat.add_sub_cancel]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hn)).pow_right _
  have hw : 1≤p := by rw [base]; exact Nat.le_add_left _ _
  have a₁ := divisor_one hx hw hq (c x (by omega)) u
  have a₂ := divisor_one (by omega) hw hq (c (x+2) (by omega)) v
  have dvd : q∣2 := by
    simpa using (Nat.modEq_iff_dvd' (show x≤x+2 by omega)).mp (a₁.trans a₂.symm)
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp dvd
  rw [Nat.odd_iff] at oddq
  omega

/-- In particular every exponent for a quotient with base 2, 3 or 5
is even or divisible by at least two distinct odd primes. -/
theorem no_small_prime_power_quotient {x y p q a : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (r : x+2∣y+2) (form : y+1=(x+1)*p^(q^a))
    (hp : p.Prime) (small : p≤5) (hq : q.Prime) (oddq : Odd q) : False := by
  by_cases even : 2∣x+1
  · have : p=2 ∨ p=3 ∨ p=5 := by
      interval_cases p <;> first | omega | exact False.elim (by revert hp;decide)
    rcases this with rfl|rfl|rfl
    · exact no_dyadic_order (b:=0) hx l r form rfl hq oddq even
    · exact no_dyadic_order (b:=1) hx l r form rfl hq oddq even
    exact no_dyadic_order (b:=2) hx l r form rfl hq oddq even
  have := odd_quotient_residue hx lt same l r form hp oddq.pow
    (Nat.odd_iff.mpr (by omega))
  have := hp.one_lt
  omega

#print axioms odd_quotient_residue
#print axioms no_dyadic_order
#print axioms no_small_prime_power_quotient
end ErdosWoods.Three.Benelux.Shared
