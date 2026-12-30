import Three.BeneluxTraceDistinct

/-!
# Distinct prime divisors at doubled indices

With w = z(z+4) the factor U(w,k+1)+U(w,k) is precisely U(z,2k+1).
The other factor contributes a new prime. Moreover z+2 is coprime
to their product when the odd prime index divides z.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open Support

theorem U.prime_distinct {z p : ℕ} (zp : 16≤z) (ev : 2∣z) (hp : p.Prime)
    (big : 5≤p) (dv : p∣z) : 3 ≤ count (U z p).natAbs := by
  obtain ⟨k,ke⟩ := hp.odd_of_ne_two (by omega)
  let S := (U z (k+1)+U z k).natAbs
  let D := (U z (k+1)-U z k).natAbs
  have xp : 0<(z:ℤ) := by omega
  have hi : (p:ℤ) < U z (k+1)+U z k := by
    have le := Nat.le_of_dvd (by omega : 0<z) dv
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have a := U.growth (z:=z) (by omega) j
    have b := U.cast z xp j
    have c := U.cast z xp (j+1)
    have lo : 1≤U z (j+1) := by omega
    rw [U.eq_3]
    rw [Nat.succ_eq_add_one]
    nlinarith only [mul_le_mul_of_nonneg_left lo xp.le,(show (p:ℤ)≤(z:ℤ) by omega),(show U z j < U z (j+1) by omega),lo]
  have e : (U z p).natAbs = S*D := by
    rw [ke,(U.doubling z k).2,sq_sub_sq,Int.natAbs_mul]
  have d : p∣S := by
    have h := ((U.at_parameter z (k+1)).add (U.at_parameter z k)).of_dvd
      (by exact_mod_cast dv : (p:ℤ)∣z)
    apply Int.natCast_dvd.mp
    apply h.dvd_iff.mpr
    rw [show (↑(k+1:ℕ):ℤ)+k=(p:ℤ) by omega]
  have sl : p<S := by unfold S;omega
  have dl : 1<D := U.gap (by omega) (by omega)
  have co : S.Coprime D := (U.cross z (by omega) k).symm
  rw [e,mul co (Nat.mul_pos (by omega) (by omega))]
  obtain ⟨r,h⟩ := d
  have lr : 1<r := by by_contra! u;nlinarith
  have dis : p.Coprime r := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    apply U.not_double hp big (by exact_mod_cast dv : (p:ℤ)∣z)
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow,Int.natAbs_natCast,e,h,pow_two]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ d) _
  rw [h,mul dis (Nat.mul_pos hp.pos (by omega))]
  exact Nat.add_le_add (Nat.add_le_add (pos hp.one_lt) (pos lr)) (pos dl)

theorem U.double_distinct {z p : ℕ} (zp : 16≤z) (ev : 4∣z) (hp : p.Prime)
    (big : 5≤p) (dv : p∣z) : 6 ≤ count (U z (2*p)).natAbs := by
  obtain ⟨k,ke⟩ := hp.odd_of_ne_two (by omega)
  let w := traceU z 2-2
  have v : w+4=((z:ℤ)+2)^2 := by unfold w traceU;norm_num [U];ring
  have t := trace_grows (z:=(z:ℤ)) (by omega) 2 (by decide)
  have wp : 0<w := by unfold w;omega
  have we : 2∣w := dvd_trans (by omega : (2:ℤ)∣z) (trace_dvd _ _)
  have id (n : ℕ) : ((z:ℤ)+2)*U w n=U z (2*n) := by
    rw [U.compose]
    have u : U z 2=(z:ℤ)+2 := by norm_num [U]
    rw [u]
  have S : U w (k+1)+U w k=U z p := by
    apply mul_left_cancel₀ (by omega : (z:ℤ)+2≠0)
    rw [mul_add,id,id,ke,show 2*(k+1)=2*k+2 by omega,U.eq_3]
    ring
  have up : 0<(U z p).natAbs := by
    have := U.growth (z:=z) (by omega) (p-1)
    rw [show p-1+1=p by omega] at this
    omega
  have wp' : 0<(U w p).natAbs := by
    have := U.growth (z:=w) (by omega) (p-1)
    rw [show p-1+1=p by omega] at this
    omega
  have wx : 4≤count (U w p).natAbs := by
    have h := (U.cross w we k).symm
    rw [S] at h
    have g := U.gap (z:=w) (by omega) (by omega : 0<k)
    rw [ke,(U.doubling w k).2,sq_sub_sq,S,Int.natAbs_mul,mul h (Nat.mul_pos up (by omega))]
    exact Nat.add_le_add (U.prime_distinct zp (by omega) hp big dv) (pos g)
  have dis : (z+2).Coprime (U w p).natAbs := by
    apply Nat.coprime_of_dvd
    intro q hq qz qu
    have dz : (q:ℤ)∣(z:ℤ)+2 := by exact_mod_cast qz
    have q4 : (q:ℤ)∣w+4 := by rw [v];exact dvd_pow dz (by decide : 2≠0)
    have c := ((U.at_minus_four w k).2.of_dvd q4)
    rw [←ke] at c
    have qd : q∣p := by exact_mod_cast c.dvd_iff.mp (Int.natCast_dvd.mpr qu)
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp qd] at qz
    have := Nat.le_of_dvd (by decide : 0<2) (by simpa using Nat.dvd_sub qz dv : p∣2)
    omega
  have c2 : 2≤count (z+2) := by
    have cp : Nat.Coprime 2 (z/2+1) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    rw [show z+2=2*(z/2+1) by omega,mul cp (by omega)]
    exact Nat.add_le_add (pos (by decide : 1<2)) (pos (by omega))
  rw [←id,Int.natAbs_mul,show ((z:ℤ)+2).natAbs=z+2 by omega,mul dis (Nat.mul_pos (by omega) wp')]
  exact Nat.add_le_add c2 wx

#print axioms U.double_distinct
end ErdosWoods.Three.Benelux.Vieta
