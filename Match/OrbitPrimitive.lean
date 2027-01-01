import Match.OrbitRadical

/-! # Detecting the maximal prime-power layers at individual primes -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three
open PowerSpacing
open private factor_period from Three.BeneluxConcentratedOrderSplit
open private single from Match.OrbitLayer
open private small_if_single from Match.OrbitSupport

/-- Above two, a prime power dividing the exponent occurs in an actual
order at one prime of each neighbour, even when the neighbour is even. -/
theorem match_orbit_primitive {x y i k w j ℓ a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (high : 2^122≤x+1)
    (pr : ℓ.Prime) (big : 2<ℓ^a) (dv : ℓ^a∣j) :
    ∃ r : ℕ, r.Prime ∧ r∣x+k ∧ ℓ^a∣orderOf (w:ZMod r) ∧ orderOf (w:ZMod r)∣j := by
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e;rw [e,pow_zero,mul_one] at v;omega)
  have wp : 1<w := by
    by_contra! h
    have u := Nat.mul_le_mul_left (x+i) (Nat.pow_le_pow_left h j)
    rw [←v,one_pow,mul_one] at u
    omega
  have an : a≠0 := by intro e;rw [e,pow_zero] at big;omega
  obtain ⟨h,e⟩ := (dvd_pow_self ℓ an).trans dv
  rw [mul_comm] at e
  have hp := Nat.pos_of_mul_pos_right (show 0<h*ℓ by omega)
  have hj : h<j := by
    have := Nat.mul_lt_mul_of_pos_left pr.one_lt hp
    rwa [mul_one,←e] at this
  have full := (match_signed_order (N:=x+k) (B:=1) lt same div hi hk adj v
    (by simp) (.inl (by simp;omega))).1 j |>.mpr (dvd_refl _)
  have z := Nat.one_lt_pow hp.ne' wp
  obtain ⟨t,eq,mo⟩ := factor_period z ℓ
  have d := (Nat.modEq_iff_dvd' (Nat.pow_pos wp.pos)).mp full.symm
  rw [e,pow_mul,eq,Nat.add_sub_cancel] at d
  obtain ⟨A,B,da,db,ab⟩ := Nat.dvd_mul.mp d
  have once : ¬ℓ^2∣B := by
    intro twice
    by_cases two : ℓ=2
    · subst ℓ
      have a2 : 2≤a := by
        by_contra! l
        rw [show a=1 by omega,pow_one] at big
        omega
      have four := (Nat.pow_dvd_pow 2 a2).trans dv
      obtain ⟨u,hu⟩ := (show 2∣h by omega)
      have aeq : t=w^h+1 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0<w^h-1 by omega)
        rw [mul_comm _ (w^h+1),←Nat.sq_sub_sq _ 1,one_pow,eq,Nat.add_sub_cancel]
      have z4 := twice.trans db
      rw [aeq,hu,mul_comm 2,pow_mul] at z4
      have : (w^u)^2%4=(w^u)%2 := by exact_mod_cast Int.sq_emod_four ((w^u):ℤ)
      omega
    exact single pr two z eq (twice.trans db)
  by_contra! bad
  have le : B≤ℓ := by
    apply small_if_single pr once
    intro r hr rd
    have dn : r∣x+k := rd.trans ⟨A,ab.symm.trans (mul_comm _ _)⟩
    have hit := full.of_dvd dn
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at hit
    have oj := orderOf_dvd_iff_pow_eq_one.mpr hit
    obtain ⟨b,ob⟩ := oj
    have lb : ℓ∣b := by
      by_contra miss
      have cp := pr.coprime_iff_not_dvd.mpr miss
      rw [ob] at dv
      exact bad r hr dn ((cp.pow_left a).dvd_of_dvd_mul_right dv) ⟨b,ob⟩
    obtain ⟨u,ub⟩ := lb
    have short : w^h ≡ 1 [MOD r] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      apply orderOf_dvd_iff_pow_eq_one.mp
      refine ⟨u,Nat.eq_of_mul_eq_mul_right pr.pos ?_⟩
      rw [←e,ob,ub];ring
    have hit := (Nat.modEq_iff_dvd' z.le).mp short.symm
    exact (Nat.prime_dvd_prime_iff_eq hr pr).mp ((mo.dvd_iff hit).mp (rd.trans db))
  have small : 2^79*B^5≤x+1 := by
    have lj : ℓ≤j := by rw [e];exact Nat.le_mul_of_pos_left _ hp
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le.trans lj) _)).trans
      (exponent_cost lt same hi v high)
  have fail := ((match_signed_order lt same div hi hk adj v ab.symm (.inl small)).1 h).mp
    ((Nat.modEq_iff_dvd' z.le).mpr da).symm
  exact hj.not_ge (Nat.le_of_dvd hp fail)

/-- For a prime-power exponent above two, two distinct primes have
exactly this order, one from each of the smaller endpoints. -/
theorem match_orbit_pair {x y w ℓ a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^122≤x+1)
    (v : y+1=(x+1)*w^(ℓ^a)) (pr : ℓ.Prime) (big : 2<ℓ^a) :
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r∣x ∧ t∣x+2 ∧ r≠t ∧
      orderOf (w:ZMod r)=ℓ^a ∧ orderOf (w:ZMod t)=ℓ^a := by
  obtain ⟨r,hr,dr,lr,ur⟩ := match_orbit_primitive (k:=0) lt same div (by decide)
    (by decide) (by decide) v high pr big (dvd_refl _)
  obtain ⟨t,ht,dt,ltt,ut⟩ := match_orbit_primitive (k:=2) lt same div (by decide)
    (by decide) (by decide) v high pr big (dvd_refl _)
  refine ⟨r,t,hr,ht,dr,dt,?_,Nat.dvd_antisymm ur lr,Nat.dvd_antisymm ut ltt⟩
  rintro rfl
  have d2 : r∣2 := (Nat.dvd_add_iff_right dr).mpr dt
  have small := Nat.le_of_dvd (by decide : 0<2) d2
  let : Fact r.Prime := ⟨hr⟩
  have nz : (w:ZMod r)≠0 := by
    intro e
    have z := orderOf_dvd_iff_pow_eq_one.mp ur
    rw [e,zero_pow (by omega)] at z
    exact zero_ne_one z
  have := Nat.le_of_dvd (show 0<r-1 by have := hr.one_lt;omega)
    (lr.trans (ZMod.orderOf_dvd_card_sub_one nz))
  omega

#print axioms match_orbit_pair
#print axioms match_orbit_primitive
end ErdosWoods.Three
