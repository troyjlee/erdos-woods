import Three.BeneluxSignFour

/-!
# Detecting an unused prime in the endpoint multiplier

Let V=(y+1)/(x+1). At each prime of V the multiplier s+1 agrees
with 3. For V equal to 5 modulo 12 this makes the Jacobi symbol of
s+1 modulo V negative. Provided two does not contribute the sign, some
odd prime q of odd multiplicity in s+1 sees V as a nonsquare. Such a
prime cannot divide either endpoint, since V is 1 at those primes.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
open scoped NumberTheorySymbols

theorem negative_factor {V : ℕ} (f : ℕ → ℕ) (A : Finset ℕ)
    (neg : J(((∏ r ∈ A, r^f r : ℕ) : ℤ) | V) = -1) :
    ∃ p ∈ A, Odd (f p) ∧ J((p:ℤ) | V) = -1 := by
  induction A using Finset.induction_on with
  | empty => simp at neg
  | @insert p A h ih =>
    rw [Finset.prod_insert h,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.pow_left] at neg
    have rest (one : J((p:ℤ) | V) ^ f p = 1) :
        ∃ q ∈ insert p A, Odd (f q) ∧ J((q:ℤ) | V) = -1 := by
      rw [one,one_mul] at neg
      obtain ⟨q,qA,odd,sg⟩ := ih neg
      exact ⟨q,Finset.mem_insert_of_mem qA,odd,sg⟩
    rcases jacobiSym.trichotomy (p:ℤ) V with z|z|z
    · by_cases e : f p = 0
      · exact rest (by rw [e,pow_zero])
      rw [z,zero_pow e,zero_mul] at neg
      contradiction
    · exact rest (by rw [z,one_pow])
    rcases Nat.even_or_odd (f p) with even|odd
    · exact rest (by rw [z,even.neg_one_pow])
    exact ⟨p,Finset.mem_insert_self _ _,odd,z⟩

private theorem change {x y s V : ℕ} (same : (x+1).primeFactors=(y+1).primeFactors)
    (m : y+1=(x+1)*V) (form : 2*V+s=2+s*(x+1)^2) (pos : 0 < V) :
    J(((s+1 : ℕ) : ℤ) | V) = J(3 | V) := by
  have expand (z : ℤ) : J(z | V) = (V.primeFactorsList.map fun p => J(z | p)).prod := by
    have hs := jacobiSym.list_prod_right (a:=z) (l:=V.primeFactorsList)
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero)
    rwa [Nat.prod_primeFactorsList pos.ne'] at hs
  rw [expand, expand]
  congr 1
  apply List.map_congr_left
  intro p hp
  have pr := Nat.prime_of_mem_primeFactorsList hp
  have pv := Nat.dvd_of_mem_primeFactors (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have px := Nat.dvd_of_mem_primeFactors (same.symm.subset (pr.mem_primeFactors
    (show p ∣ y+1 by rw [m];exact dvd_mul_of_dvd_right pv _) (by omega)))
  have l := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right pv 2)
  have r := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_pow px (by decide : 2 ≠ 0)) s)
  have h : s ≡ 2 [MOD p] := by
    simpa [form] using ((l.add_right s).symm.trans (form.symm ▸ r.add_left 2 :
      2*V+s ≡ 2+0 [MOD p]))
  simpa only [Nat.cast_ofNat] using jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr
    (show s+1 ≡ 3 [MOD p] from h.add_right 1))

/-- The sign argument only needs the middle support. -/
theorem negative_prime {x y s V : ℕ} (same : (x+1).primeFactors=(y+1).primeFactors)
    (m : y+1=(x+1)*V) (form : 2*V+s=2+s*(x+1)^2) (h4 : V%4=1)
    (h3 : V%3=2) (two : V%8=1 ∨ s%2=0) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ s+1 ∧ Odd ((s+1).factorization q) ∧
      J((V:ℤ) | q) = -1 ∧ ¬q ∣ x*(x+2) := by
  have ov : V%2 = 1 := by omega
  have j3 : J(3 | V) = -1 := by
    have z := jacobiSym.quadratic_reciprocity_if ov (by decide : 3%2=1)
    have r := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr
      (show V ≡ 2 [MOD 3] from h3))
    rw [Nat.cast_ofNat,jacobiSym.at_two (by decide : Odd 3),ZMod.χ₈_nat_eq_if_mod_eight] at r
    rw [ite_eq_right (by omega),Nat.cast_ofNat] at z
    rw [z,r]
    decide
  have n := (change same m form (by omega)).trans j3
  have e := Nat.prod_primeFactors_pow_factorization (show s+1 ≠ 0 by omega)
  rw [e] at n
  obtain ⟨q,hq,odd,sg⟩ := negative_factor _ _ n
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have ne : q ≠ 2 := by
    rintro rfl
    rw [Nat.cast_ofNat,jacobiSym.at_two (Nat.odd_iff.mpr ov),
      ZMod.χ₈_nat_eq_if_mod_eight] at sg
    split_ifs at sg;omega
  have neg : J((V:ℤ) | q) = -1 := by
    have r := jacobiSym.quadratic_reciprocity_if ov (pr.eq_two_or_odd.resolve_left ne)
    rw [ite_eq_right (by omega),sg] at r
    exact r.symm
  refine ⟨q,pr,ne,dv,odd,neg,?_⟩
  intro bad
  have z : 2*V = 2 + s*(x*(x+2)) := by linarith only [form]
  have v : V ≡ 1 [MOD q] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (pr.coprime_iff_not_dvd.mpr (fun h => ne ((Nat.prime_dvd_prime_iff_eq
        pr Nat.prime_two).mp h))).gcd_eq_one
    rw [z,mul_one]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right bad s)).add_left 2
  have one := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr v)
  rw [neg,Nat.cast_one,jacobiSym.one_left] at one
  contradiction

/-- An odd prime of odd multiplicity in s+1 lies outside both endpoint
supports. The condition x even can be replaced by 8 dividing s. -/
theorem unused_prime {x y s V : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : y+1=(x+1)*V) (r : x+2 ∣ y+2)
    (eq : 2*(y-x)=x*(x+1)*(x+2)*s)
    (ev : 2 ∣ x ∨ 8 ∣ s) (ctr : 3 ∣ x+1) (res : s%3=1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ s+1 ∧ Odd ((s+1).factorization q) ∧
      J((V:ℤ) | q) = -1 ∧ ¬q ∣ x*(x+2) := by
  have form : 2*V+s=2+s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    linarith only [eq,m,Nat.sub_add_cancel lt.le]
  have h3 : V%3=2 := by
    have := dvd_mul_of_dvd_right (ctr.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) s
    omega
  apply negative_prime (same 1 (by decide)) m form _ h3
  all_goals
    rcases ev with even | mult
    · have cmp := triple_mod_eight hx (hx.trans lt) same
      have align : x%8=y%8 := by
        rcases (show 4 ∣ x ∨ 4 ∣ x+2 by omega) with d|d
        · have := d.trans l; omega
        have := d.trans r; omega
      have cc : x+1 ≡ (x+1)*V [MOD 8] := by rw [←m,Nat.ModEq];omega
      have cp : Nat.Coprime 8 (x+1) := (Nat.coprime_two_right.mpr
        (Nat.odd_iff.mpr (show (x+1)%2=1 by omega))).symm.pow_left 3
      have one : 1 ≡ V [MOD 8] := Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one
        (by simpa using cc)
      have : V%8=1 := one.symm
      omega
    · have := dvd_mul_of_dvd_left mult ((x+1)^2)
      omega

#print axioms negative_prime
#print axioms unused_prime
end ErdosWoods.Three.Benelux.Shared
