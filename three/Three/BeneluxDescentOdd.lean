import Three.BeneluxDescentSquare

/-!
# Odd initial term and two dividing entries

Failure of the upper exterior comparison then requires the entire factor
a+2 in D. After removing it, E−1 contains a prime square. For E below ten
this leaves only five and nine. Either would force a large power of two
in a quotient with an incompatible residue modulo 32.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

private theorem power32 {s : ℕ} (hs : 16 < s) (d : rad s ∣ 8) : 32 ∣ s := by
  have grow {t : ℕ} (dt : t ∣ s) (lt : t < s) : 2*t ∣ s := by
    obtain ⟨k,hk⟩ := dt
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by rintro rfl;omega)
    have ds : q ∣ s := by rw [hk]; exact dvd_mul_of_dvd_right dq _
    have dr : q ∣ rad s := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hq,ds,by omega⟩)
    have q2 := hq.dvd_of_dvd_pow (show q ∣ 2^3 from dr.trans d)
    have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
    subst q
    rw [hk,mul_comm 2]
    exact mul_dvd_mul (dvd_refl t) dq
  have d2 : 2 ∣ s := grow (one_dvd _) (by omega)
  have d4 : 4 ∣ s := grow d2 (by omega)
  have d8 : 8 ∣ s := grow d4 (by omega)
  have d16 : 16 ∣ s := grow d8 (by omega)
  exact grow d16 hs

private theorem tiny {s E u p : ℕ} (hs : 16 < s) (eq : s+(E-1) = E*u^2)
    (e : 1 < E) (hp : p.Prime) (div : p^2 ∣ E-1) (d : rad s ∣ E-1) : 10 ≤ E := by
  by_contra! low
  have p2 := hp.two_le
  have p3 := Nat.le_of_dvd (show 0<E-1 by omega) div
  have two : p=2 := by
    by_contra! n
    have := Nat.pow_le_pow_left (show 3≤p by omega) 2
    omega
  subst p
  norm_num at div
  have de : E = 5 ∨ E = 9 := by omega
  have t := power32 hs (d.trans (by rcases de with rfl|rfl <;> decide))
  have mod : E*u^2 ≡ E-1 [MOD 32] := by
    rw [←eq]
    simpa using (Nat.modEq_zero_iff_dvd.mpr t).add_right (E-1)
  let f : Fin 32 := ⟨u%32,Nat.mod_lt _ (by decide)⟩
  have red : f.val ≡ u [MOD 32] := Nat.mod_mod _ _
  have res := ((red.pow 2).mul_left E).trans mod
  change (E*f.val^2)%32 = (E-1)%32 at res
  have check : ∀ i : Fin 32, (5*i.val^2)%32 ≠ 4 ∧ (9*i.val^2)%32 ≠ 8 := by decide
  rcases de with rfl|rfl
  · exact (check f).1 res
  · exact (check f).2 res

theorem odd_failure {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a)
    (bad : oddGcd a b < upperG a b) :
    ∃ E : ℕ, gap a b = (a+2)*E ∧ 10 ≤ E ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ a+1 ∧ p^2 ∣ E-1 := by
  obtain ⟨p,pr,d,_,pp⟩ := upper_square_obstruction ha lt left right l r bad
  have j := jump (oddGcd_coprime (by omega : 0<a))
    (oddGcd_coprime (by omega : 0<a+2)) bad
  change oddGcd a b+2 ≤ upperG a b at j
  rw [Nat.odd_iff] at odd
  have g : oddGcd a b = a := by
    unfold oddGcd
    rw [Nat.gcd_eq_left l,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ a by omega),
      pow_zero,Nat.div_one]
  have h : upperG a b = a+2 := Nat.le_antisymm
    (Nat.le_of_dvd (by omega) (oddGcd_dvd _ _).1) (by omega)
  have t : upperLow a b = 1 := by
    change (a+2) / upperG a b = 1
    rw [h,Nat.div_self (by omega)]
  let E := gap a b / upperG a b
  have eq : gap a b = (a+2)*E := by
    conv_rhs => lhs; rw [←h]
    exact (upper_factor a b).symm
  have n : 1 ≠ E := by
    simpa only [base_of_divides l r (by omega),t,one_mul] using
      upper_ne (by omega) lt left right
  have el : 1 < E := by
    have pos := gap_pos lt
    have ep := Nat.pos_of_mul_pos_left (eq ▸ pos : 0<(a+2)*E)
    omega
  have sp : spread (upperLow a b) (gap a b / upperG a b) = E-1 := by
    change spread (upperLow a b) E = E-1
    rw [t]; unfold spread; omega
  rw [sp] at pp
  refine ⟨E,eq,?_,p,pr,d,pp⟩
  have u := (steps lt).2
  unfold low at u
  rw [Nat.gcd_eq_left r,Nat.div_self (Nat.succ_pos _),Nat.gcd_eq_left l,eq] at u
  have c := upper_centre lt
  rw [base_of_divides l r (by omega),one_mul] at c
  have rd := (high_support (by omega : 0<a+1) (by omega : a+1<b+1) right).trans
    (c.rising_dvd (by omega))
  rw [sp] at rd
  apply tiny (u:=a+1) _ _ el pr pp rd
  · rw [u]
    have l1 := Nat.mul_le_mul (show 3 ≤ a by omega)
      (Nat.mul_le_mul (show 5 ≤ a+2 by omega) (show 2 ≤ E by omega))
    omega
  · rw [u]
    have e1 := Nat.sub_add_cancel el.le
    nlinarith

theorem odd_upper {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a)
    (small : gap a b < 10*(a+2)) : upperG a b ≤ oddGcd a b := by
  by_contra! bad
  obtain ⟨E,eq,h,_⟩ := odd_failure ha lt left right l r odd bad
  exact small.not_ge (by rw [eq,mul_comm 10];exact Nat.mul_le_mul_left _ h)

#print axioms odd_failure
#print axioms odd_upper
end ErdosWoods.Three.Benelux.Descent
