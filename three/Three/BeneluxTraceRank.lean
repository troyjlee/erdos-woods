import Three.BeneluxTraceMixed

/-!
# When a shared prime can obstruct transfer

If the reduction to stride p gives a nonsquare, p divides the
half-trace at the complementary stride q. It then divides U(q).
Unless p divides the discriminant, Frobenius gives a common
factor of q and one of p−1 and p+1.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem no_adjacent {z : ℤ} {p a b : ℕ} (hp : p.Prime) (bp : 1<b)
    (da : (p:ℤ)∣U z a) (db : (p:ℤ)∣U z b) (co : a.Coprime b) : False := by
  obtain ⟨m,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime co bp
  let k := a*m/b
  have eq : a*m=b*k+1 := by
    have t := Nat.mod_add_div (a*m) b
    rw [inv] at t;unfold k;omega
  have d1 : (p:ℤ) ∣ U z (b*k+1) := by
    rw [←eq,U.compose];exact dvd_mul_of_dvd_left da _
  have d0 : (p:ℤ) ∣ U z (b*k) := by
    rw [U.compose];exact dvd_mul_of_dvd_left db _
  have d : (p:ℤ)∣1 := by
    rw [←U.pell z (b*k)]
    exact dvd_sub (dvd_add (dvd_pow d0 (by decide)) (dvd_pow d1 (by decide)))
      (dvd_mul_of_dvd_right d1 _)
  exact hp.not_dvd_one (by exact_mod_cast d)

theorem deltaU_rank {z : ℤ} {p r : ℕ} (hp : p.Prime) (p3 : 3≤p)
    (h : (p:ℤ)∣deltaU z r) :
    (p∣2*r+1 ∧ (p:ℤ)∣z+4) ∨ ¬(2*r+1).Coprime (p-1) ∨ ¬(2*r+1).Coprime (p+1) := by
  have d : (p:ℤ)∣U z (2*r+1) := by
    rw [(U.doubling z r).2,sq_sub_sq];exact dvd_mul_of_dvd_right h _
  have c := trace_prime hp z
  have b := (c.sub_right 2).mul ((c.sub_right 2).add_right 4)
  rw [trace_norm,add_sub_cancel_right] at b
  have e : U z (p-1)*U z (p+1) = U z p ^ 2 - 1 := by
    have t := U.pell z (p-1)
    have u := U.eq_3 z (p-1)
    rw [show p-1+1=p by omega] at t u
    rw [show (p-1).succ.succ=p+1 by omega] at u
    rw [u]
    linear_combination -t
  have dv : (p:ℤ)∣z*(z+4)*(U z (p-1)*U z (p+1)) := by
    rw [e,mul_sub,mul_one]
    exact (Int.modEq_iff_dvd.mp b.symm)
  have pr := Nat.prime_iff_prime_int.mp hp
  rcases pr.dvd_mul.mp dv with l|l
  · rcases pr.dvd_mul.mp l with u|u
    · have one : (p:ℤ)∣1 := by
        have f := u.trans (U.residue z r)
        unfold deltaU at h
        simpa using dvd_sub h f
      exact (hp.not_dvd_one (by exact_mod_cast one)).elim
    left
    have j := ((U.at_minus_four z r).2.of_dvd u).dvd_iff.mp d
    exact ⟨by exact_mod_cast j,u⟩
  right
  rcases pr.dvd_mul.mp l with a|a
  · exact .inl (no_adjacent hp (by omega) d a)
  · exact .inr (no_adjacent hp (by omega) d a)

theorem orbit_shared {z b : ℤ} {n r k : ℕ} (lo : 16≤z) (ev : 16∣z)
    (sq : U z (n+1)-U z n=b^2) (idx : 2*n+1=(2*r+1)*(2*k+1))
    (big : 0<r) (hp : (2*k+1).Prime)
    (test : ∀ {c u : ℤ}, 5776≤c → 16∣c → deltaU c k=u^2 → False) :
    ((2*k+1)∣2*r+1 ∧ (↑(2*k+1:ℕ):ℤ)∣z+4) ∨
      ¬(2*r+1).Coprime (2*k+1-1) ∨ ¬(2*r+1).Coprime (2*k+1+1) := by
  rcases deltaU_prime (by omega : 0<z) (by omega) idx hp sq with ⟨u,e⟩|⟨a,d⟩
  · exact (test (trace_odd_high lo big) (ev.trans (trace_dvd z (2*r+1))) e).elim
  exact deltaU_rank hp (by have := hp.two_le;omega) d

#print axioms orbit_shared
end ErdosWoods.Three.Benelux.Vieta
