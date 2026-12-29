import Three.BeneluxScorePrimes

/-!
# The endpoint multiplier 51

Coprimality separates the two prime bases in 52. At the center prime
7 the exponent of 13 must be even. At the endpoint prime 13 the
exponent of 2 must also be even, since 2^6 is minus one there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Shared

private theorem square_power {p n m : ℕ} (q : ℕ)
    (h : p^n ≡ 1 [MOD m]) (half : (p^q)^2 ≡ 1 [MOD m])
    (ne : ¬p^q ≡ 1 [MOD m]) : ∃ u : ℕ, p^n = u^2 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · exact ⟨p^k, by rw [hk,pow_add,pow_two]⟩
  exfalso
  have f := h.pow q
  rw [one_pow,Nat.pow_right_comm,hk,pow_succ,pow_mul] at f
  have g := (half.pow k).mul_right (p^q)
  rw [one_pow,one_mul] at g
  exact ne (g.symm.trans f)

private theorem force_square {U p : ℕ} (base : U = p^U.primeFactorsList.length)
    (alt : p = 2 ∨ p = 13) (seven : U ≡ 1 [MOD 7])
    (thirteen : p = 2 → U ≡ 1 [MOD 13]) : ∃ u : ℕ, U = u^2 := by
  rcases alt with rfl|rfl
  · have h := thirteen rfl
    rw [base] at h ⊢
    exact square_power 6 h (by decide) (by decide)
  rw [base] at seven ⊢
  exact square_power 1 seven (by decide) (by decide)

theorem fifty_one {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (r : x+2 ∣ y+2)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*51) (seven : 7 ∣ x+1) :
    (∃ u v : ℕ, y = x*u^2 ∧ y+2 = (x+2)*v^2) ∧ 51 ≤ (x+1)^2 := by
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨up,wp,cp,support⟩ := endpoint_support (by omega) lt
    (same 0 (by decide)).symm.subset (same 2 (by decide)).symm.subset l r eq
  have bases (p : ℕ) (pr : p.Prime) (d : p ∣ U*W) : p = 2 ∨ p = 13 := by
    have h : p ∣ 2^2*13 := (support p pr d).1
    rcases pr.dvd_mul.mp h with a|b
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (pr.dvd_of_dvd_pow a)).resolve_left pr.ne_one)
    exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 13)).mp b).resolve_left pr.ne_one)
  obtain ⟨p,hp,du⟩ := Nat.exists_prime_and_dvd (show U ≠ 1 by omega)
  obtain ⟨q,hq,dw⟩ := Nat.exists_prime_and_dvd (show W ≠ 1 by omega)
  have pu := bases p hp (dvd_mul_of_dvd_left du W)
  have qw := bases q hq (dvd_mul_of_dvd_right dw U)
  have dis (d : ℕ) (pr : d.Prime) (a : d ∣ U) (b : d ∣ W) : False := by
    have t := Nat.dvd_gcd a b
    rw [cp.gcd_eq_one] at t
    exact pr.ne_one (Nat.eq_one_of_dvd_one t)
  have ne : p ≠ q := by rintro e; exact dis p hp du (e.symm ▸ dw)
  have u : U = p^U.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dvd
    have t := bases d hd (dvd_mul_of_dvd_left dvd W)
    have m : d ≠ q := fun e => dis d hd dvd (e.symm ▸ dw)
    omega
  have w : W = q^W.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro d hd dvd
    have t := bases d hd (dvd_mul_of_dvd_right dvd U)
    have m : d ≠ p := fun e => dis d hd (e.symm ▸ du) dvd
    omega
  have px : p ∣ x := Nat.dvd_of_mem_primeFactors ((same 0 (by decide)).symm.subset
    (hp.mem_primeFactors (show p ∣ y by rw [l];exact dvd_mul_of_dvd_right du _) (by omega)))
  have qx : q ∣ x+2 := Nat.dvd_of_mem_primeFactors ((same 2 (by decide)).symm.subset
    (hq.mem_primeFactors (show q ∣ y+2 by rw [r];exact dvd_mul_of_dvd_right dw _) (by omega)))
  have e : 2*y = 2*x + x*(x+1)*(x+2)*51 := by omega
  have f : 2*U = 2 + (x+1)*(x+2)*51 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x)
    linarith only [e,l]
  have g : 2*W = 2 + x*(x+1)*51 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+2)
    linarith only [e,r]
  have u₇ : U ≡ 1 [MOD 7] := by
    have d : 7 ∣ (x+1)*(x+2)*51 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seven _) _
    unfold Nat.ModEq
    omega
  have w₇ : W ≡ 1 [MOD 7] := by
    have d : 7 ∣ x*(x+1)*51 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right seven _) _
    unfold Nat.ModEq
    omega
  obtain ⟨i,hi⟩ := force_square u pu u₇ (by
    intro t
    have dq : 13 ∣ x+2 := (show q = 13 by omega) ▸ qx
    have d : 13 ∣ (x+1)*(x+2)*51 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dq _) _
    unfold Nat.ModEq
    omega)
  obtain ⟨j,hj⟩ := force_square w qw w₇ (by
    intro t
    have dp : 13 ∣ x := (show p = 13 by omega) ▸ px
    have d : 13 ∣ x*(x+1)*51 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dp _) _
    unfold Nat.ModEq
    omega)
  have big : 13 ≤ x+2 := by
    have pl := Nat.le_of_dvd (by omega : 0 < x) px
    have ql := Nat.le_of_dvd (by omega : 0 < x+2) qx
    omega
  exact ⟨⟨i,j,by rw [l,hi],by rw [r,hj]⟩,
    le_trans (by decide : 51 ≤ 12^2) (Nat.pow_le_pow_left (by omega) _)⟩

#print axioms fifty_one
end ErdosWoods.Three.Benelux.Shared
