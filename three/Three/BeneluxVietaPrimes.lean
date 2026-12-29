import Three.BeneluxVietaOrbit

/-!
# Elimination of the two exceptional Chebyshev indices

If a prime divides the integral ratio, it divides both u−1 and v−1,
hence forces z = 4 in its residue field. At index two this leaves
the primes 41 and 7 in the respective orientations. Neither passes
the power-of-two test for z+2.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem Law.at_prime {z u v : ℤ} (h : Law z u v)
    (c : Covers (v-1) (u-1)) {p : ℕ} (hp : p.Prime) (d : (p:ℤ) ∣ v-1) :
    z ≡ 4 [ZMOD (p:ℤ)] := by
  have eu := (Int.modEq_iff_dvd.mpr (c p hp d)).symm
  have ev := (Int.modEq_iff_dvd.mpr d).symm
  have hn : N u v ≡ 1 [ZMOD (p:ℤ)] := by
    simpa only [N,show (1:ℤ)+1-1*1 = 1 by decide] using (eu.add ev).sub (eu.mul ev)
  have e : (u+v)^2 ≡ 4 [ZMOD (p:ℤ)] := (eu.add ev).pow 2
  rw [show (u+v)^2 = z*N u v from h] at e
  simpa only [mul_one] using (hn.mul_left z).symm.trans e

private theorem powers {z : ℤ} (hz : 3 ≤ (z+2).natAbs)
    (c : Covers (z+2) z) : ∃ n : ℕ, z+2 = 2^n ∨ z+2 = -2^n := by
  have e : (z+2).natAbs = 2^(z+2).natAbs.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp dp
    have h := Int.natCast_dvd.mpr dp
    have h2 : (p:ℤ) ∣ 2 := by simpa using dvd_sub h (c p hp h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h2)
  refine ⟨(z+2).natAbs.primeFactorsList.length,?_⟩
  have a := Int.natAbs_eq (z+2)
  rw [e] at a
  push_cast at a
  exact a

private theorem forward_test {z : ℤ} (hz : 3 ≤ (z+2).natAbs)
    (c : Covers (z+2) z) (e : z ≡ 4 [ZMOD 41]) : False := by
  have a : z+2 ≡ 6 [ZMOD 41] := e.add_right 2
  have h := a.pow 20
  have t : (z+2)^20 ≡ 1 [ZMOD 41] := by
    obtain ⟨n,g|g⟩ := powers hz c
    · rw [g,pow_right_comm]
      simpa only [one_pow] using (show (2:ℤ)^20 ≡ 1 [ZMOD 41] by decide).pow n
    · rw [g,show (-(2:ℤ)^n)^20 = (2^n)^20 by ring,pow_right_comm]
      simpa only [one_pow] using (show (2:ℤ)^20 ≡ 1 [ZMOD 41] by decide).pow n
  exact (by decide : ¬ ((6:ℤ)^20 ≡ 1 [ZMOD 41])) (h.symm.trans t)

private theorem backward_test {z : ℤ} (hz : 3 ≤ (z+2).natAbs)
    (c : Covers (z+2) z) (e : z ≡ 4 [ZMOD 7]) (k : ℕ)
    (dk : 1+z*(z+2-1) = 7^k) : False := by
  have a : z+2 ≡ 6 [ZMOD 7] := e.add_right 2
  have h : (8:ℤ) ∣ z+2 := by
    obtain ⟨n,g⟩ := powers hz c
    have big : 3 ≤ n := by
      unfold Int.ModEq at a
      by_contra! h
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;> norm_num at g <;> omega
    have d : (8:ℤ) ∣ 2^n := pow_dvd_pow 2 big
    rcases g with g|g <;> rw [g] <;> simpa
  have b : (7:ℤ)^k ≡ 3 [ZMOD 8] := by
    rw [←dk]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(z-1)*((z+2)/8),?_⟩
    have eq := Int.mul_ediv_cancel' h
    linear_combination (z-1) * eq
  have alt : (7:ℤ)^k ≡ 1 [ZMOD 8] ∨ (7:ℤ)^k ≡ 7 [ZMOD 8] := by
    clear dk b
    induction k with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h|h
      · exact .inr (h.mul_right 7)
      · exact .inl ((h.mul_right 7).trans (by decide))
  rcases alt with alt|alt
  · exact (by decide : ¬ ((3:ℤ) ≡ 1 [ZMOD 8])) (b.symm.trans alt)
  · exact (by decide : ¬ ((3:ℤ) ≡ 7 [ZMOD 8])) (b.symm.trans alt)

theorem no_forward {z u v : ℤ} (h : Law z u v) (hz : 3 ≤ (z+2).natAbs)
    (hv : v < 0) (c : Covers (v-1) (u-1)) (cj : Covers (z+2) z)
    (eu : u = -z*(z+2)*((z+2)^2-1-(z+2)))
    (ev : v = z*((z+2)^2-1)*((z+2)^2-1-(z+2))) : False := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show (v-1).natAbs ≠ 1 by omega)
  have d := Int.natCast_dvd.mpr dp
  have ez := h.at_prime c hp d
  have ej := ez.add_right 2
  have eb := (ej.pow 2).sub_right 1
  have r : u ≡ -696 [ZMOD (p:ℤ)] := eu.symm ▸ (ez.neg.mul ej).mul (eb.sub ej)
  have s : v ≡ 4060 [ZMOD (p:ℤ)] := ev.symm ▸ (ez.mul eb).mul (eb.sub ej)
  have h₁ : (p:ℤ) ∣ -697 := (r.sub_right 1).dvd_iff.mp (c p hp d)
  have h₂ : (p:ℤ) ∣ 4059 := (s.sub_right 1).dvd_iff.mp d
  have h₃ : (p:ℤ) ∣ 41 := dvd_add (dvd_mul_of_dvd_left h₁ 64) (dvd_mul_of_dvd_left h₂ 11)
  have eq : p = 41 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp
    (by exact_mod_cast h₃)
  exact forward_test hz cj (by subst p; exact ez)

theorem no_backward {z u v : ℤ} (h : Law z u v) (hz : 3 ≤ (z+2).natAbs)
    (hv : v < 0) (c : Covers (v-1) (u-1)) (cj : Covers (z+2) z)
    (eu : u = z*(z+2)*(z+2-1)) (ev : v = -z*(z+2-1)) : False := by
  have only (p : ℕ) (hp : p.Prime) (d : (p:ℤ) ∣ v-1) : p = 7 := by
    have ez := h.at_prime c hp d
    have ej := ez.add_right 2
    have r : u ≡ 120 [ZMOD (p:ℤ)] := eu.symm ▸ (ez.mul ej).mul (ej.sub_right 1)
    have s : v ≡ -20 [ZMOD (p:ℤ)] := ev.symm ▸ ez.neg.mul (ej.sub_right 1)
    have h₁ : (p:ℤ) ∣ 119 := (r.sub_right 1).dvd_iff.mp (c p hp d)
    have h₂ : (p:ℤ) ∣ -21 := (s.sub_right 1).dvd_iff.mp d
    have h₃ : (p:ℤ) ∣ 7 := by
      convert dvd_sub (dvd_mul_of_dvd_left h₂ (-6)) h₁ using 1
      norm_num
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp (by exact_mod_cast h₃)
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show (v-1).natAbs ≠ 1 by omega)
  have d := Int.natCast_dvd.mpr dp
  have ep := only p hp d
  subst p
  have pw := Nat.eq_prime_pow_of_unique_prime_dvd (p:=7) (n:=(v-1).natAbs)
    (by omega) (fun pr dv => only _ pr (Int.natCast_dvd.mpr dv))
  have eq : (1:ℤ)-v = 7^(v-1).natAbs.primeFactorsList.length := by
    change 1-v = ((7:ℕ):ℤ)^(v-1).natAbs.primeFactorsList.length
    rw [←Int.natCast_pow,←pw]
    omega
  exact backward_test hz cj (h.at_prime c hp d) _ (by rw [←eq,ev]; ring)

end ErdosWoods.Three.Benelux.Vieta
