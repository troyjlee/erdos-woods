import Match.OrbitPrimitive

/-! # Two distinct prime factors of the prime-power cyclotomic value -/

set_option autoImplicit false
namespace ErdosWoods.Three

theorem match_orbit_cyclotomic {x y w ℓ a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^122≤x+1)
    (v : y+1=(x+1)*w^(ℓ^(a+1))) (pr : ℓ.Prime) (big : 2<ℓ^(a+1)) :
    let C := (w^(ℓ^(a+1))-1)/(w^(ℓ^a)-1)
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r≠t ∧ r∣x ∧ t∣x+2 ∧ r*t∣C := by
  intro C
  obtain ⟨r,t,hr,ht,dr,dt,ne,er,et⟩ := match_orbit_pair lt same div high v pr big
  have wp : 1<w := by
    by_contra! h
    have u := Nat.mul_le_mul_left (x+1) (Nat.pow_le_pow_left h (ℓ^(a+1)))
    rw [←v,one_pow,mul_one] at u
    omega
  have hit (b : ℕ) (pb : b.Prime) (e : orderOf (w:ZMod b)=ℓ^(a+1)) : b∣C := by
    have iff (n : ℕ) : b∣w^n-1 ↔ ℓ^(a+1)∣n := by
      rw [←Nat.modEq_iff_dvd' (show 1≤w^n from Nat.pow_pos wp.pos),Nat.ModEq.comm,
        ←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,←orderOf_dvd_iff_pow_eq_one,e]
    have db := (iff _).mpr (dvd_refl _)
    have miss : ¬b∣w^(ℓ^a)-1 := by
      rw [iff]
      exact fun d => (Nat.pow_lt_pow_right pr.one_lt (Nat.lt_succ_self a)).not_ge
        (Nat.le_of_dvd (Nat.pow_pos pr.pos) d)
    have h : w^(ℓ^a)-1 ∣ w^(ℓ^(a+1))-1 := by
      rw [pow_succ ℓ a,pow_mul]
      exact (Nat.modEq_iff_dvd' (show 1≤(w^(ℓ^a))^ℓ from Nat.pow_pos (Nat.pow_pos wp.pos))).mp
        (by simpa using (((Nat.modEq_iff_dvd' (show 1≤w^(ℓ^a) from
          Nat.pow_pos wp.pos)).mpr (dvd_refl _)).pow ℓ))
    have dv : b∣(w^(ℓ^a)-1)*C := by unfold C; rwa [Nat.mul_div_cancel' h]
    exact (pb.dvd_mul.mp dv).resolve_left miss
  exact ⟨r,t,hr,ht,ne,dr,dt,(hr.coprime_iff_not_dvd.mpr
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq hr ht).mp d))).mul_dvd_of_dvd_of_dvd
    (hit _ hr er) (hit _ ht et)⟩

#print axioms match_orbit_cyclotomic
end ErdosWoods.Three
