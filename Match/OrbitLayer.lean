import Match.OrbitOrders
import Mathlib.NumberTheory.Multiplicity

/-!
# Prime-power layers of a signed period

For each prime power ℓ^a dividing j, the part of a neighbour supporting
that order must be large. The cyclic factor (z^ℓ−1)/(z−1), z=w^(j/ℓ),
contains at most one factor ℓ, except possibly when ℓ=2 and z is minus
one modulo four. In that case a=1 and we exchange the two signs.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1100

namespace ErdosWoods.Three
open Benelux
namespace PowerSpacing

open private factor_period from Three.BeneluxConcentratedOrderSplit

private theorem single {ℓ z t : ℕ} (pr : ℓ.Prime) (odd : ℓ≠2) (big : 1<z)
    (e : z^ℓ=(z-1)*t+1) : ¬ℓ^2∣t := by
  let : Fact ℓ.Prime := ⟨pr⟩
  intro d
  have dt := (dvd_pow_self _ (by decide : 2≠0)).trans d
  have eq : z^ℓ ≡ 1 [MOD ℓ] := by
    rw [e]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dt (z-1))).add_right 1
  have m : z ≡ 1 [MOD ℓ] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,ZMod.pow_card] at eq
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have nd : ¬ℓ∣z := fun hz => pr.not_dvd_one ((m.dvd_iff (dvd_refl ℓ)).mp hz)
  have pc := padicValNat.pow_sub_pow (pr.odd_of_ne_two odd) big
    ((Nat.modEq_iff_dvd' big.le).mp m.symm) nd pr.ne_zero
  have tpos : 0<t := by
    have := Nat.one_lt_pow pr.ne_zero big
    by_contra! h
    rw [show t=0 by omega,mul_zero] at e
    omega
  rw [one_pow,e,Nat.add_sub_cancel,padicValNat.mul (by omega) tpos.ne',
    padicValNat.self pr.one_lt] at pc
  have := (padicValNat_dvd_iff_le tpos.ne').mp d
  omega

private theorem layer_prime {ℓ a r h w t : ℕ} (pr : ℓ.Prime)
    (ha : ℓ^a∣h*ℓ) (wp : 1<w) (hp : 0<h)
    (e : (w^h)^ℓ=(w^h-1)*t+1) (m : t ≡ ℓ [MOD w^h-1])
    (hr : r.Prime) (dr : r∣t) (ne : r≠ℓ) : ℓ^a∣r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hit : w^(h*ℓ) ≡ 1 [MOD r] := by
    rw [pow_mul,e]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dr (w^h-1))).add_right 1
  have miss : ¬w^h ≡ 1 [MOD r] := by
    intro u
    have d := (Nat.modEq_iff_dvd' (Nat.pow_pos wp.pos : 1≤w^h)).mp u.symm
    exact ne ((Nat.prime_dvd_prime_iff_eq hr pr).mp ((m.dvd_iff d).mp dr))
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at hit miss
  have nz : (w:ZMod r)≠0 := by
    intro z
    rw [z,zero_pow (Nat.mul_pos hp pr.pos).ne'] at hit
    exact zero_ne_one hit
  obtain ⟨b,bval⟩ := orderOf_dvd_iff_pow_eq_one.mpr hit
  have cp : ℓ.Coprime b := by
    apply pr.coprime_iff_not_dvd.mpr
    rintro ⟨t,bt⟩
    apply miss
    apply orderOf_dvd_iff_pow_eq_one.mp
    refine ⟨t,Nat.eq_of_mul_eq_mul_right pr.pos ?_⟩
    rw [bval,bt];ring
  rw [bval] at ha
  exact ((cp.pow_left a).dvd_of_dvd_mul_right ha).trans (ZMod.orderOf_dvd_card_sub_one nz)

theorem split_layer {ℓ a w h n : ℕ} (pr : ℓ.Prime) (ha : ℓ^a∣h*ℓ)
    (wp : 1<w) (hp : 0<h) (per : w^(h*ℓ) ≡ 1 [MOD n]) :
    ∃ N B : ℕ, n=N*B ∧ (w^h ≡ 1 [MOD N] ∨ N∣w^h+1) ∧ ¬ℓ^2∣B ∧
      ∀ r : ℕ, r.Prime → r∣B → r≠ℓ → ℓ^a∣r-1 := by
  have big := Nat.one_lt_pow hp.ne' wp
  obtain ⟨t,e,m⟩ := factor_period big ℓ
  have d := (Nat.modEq_iff_dvd' (Nat.pow_pos wp.pos)).mp per.symm
  rw [pow_mul,e,Nat.add_sub_cancel] at d
  obtain ⟨U,V,du,dv,uv⟩ := Nat.dvd_mul.mp d
  have use (small : ¬ℓ^2∣t) : ¬ℓ^2∣V := fun bad => small (bad.trans dv)
  by_cases dt : ℓ^2∣t
  · have l2 : ℓ=2 := by
      by_contra ne
      exact single pr ne big e dt
    subst ℓ
    have pow : t=w^h+1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<w^h-1 by omega)
      rw [mul_comm _ (w^h+1),←Nat.sq_sub_sq _ 1,one_pow,e,Nat.add_sub_cancel]
    rw [pow] at dv dt
    have hodd : ¬2∣h := by
      rintro ⟨u,hu⟩
      rw [hu,mul_comm 2,pow_mul] at dt
      have hz : (w^u)^2%4=(w^u)%2 := by exact_mod_cast Int.sq_emod_four ((w^u):ℤ)
      omega
    have low : a≤1 := by
      by_contra! large
      have four := (Nat.pow_dvd_pow 2 (show 2≤a by omega)).trans ha
      omega
    refine ⟨V,U,uv.symm.trans (mul_comm _ _),.inr dv,fun b => ?_,?_⟩
    · have := b.trans du
      omega
    intro r hr _ ne
    apply (Nat.pow_dvd_pow _ low).trans
    rw [pow_one]
    have := hr.odd_of_ne_two ne
    rw [Nat.odd_iff] at this
    omega
  exact ⟨U,V,uv.symm,.inl ((Nat.modEq_iff_dvd' big.le).mpr du).symm,use dt,
    fun _ hr dr => layer_prime pr ha wp hp e m hr (dr.trans dv)⟩

private theorem unramified {ℓ a B : ℕ} (pr : ℓ.Prime) (once : ¬ℓ^2∣B)
    (r : ∀ p : ℕ, p.Prime → p∣B → p≠ℓ → ℓ^a∣p-1) :
    ∃ D : ℕ, D∣B ∧ B≤ℓ*D ∧ ∀ p : ℕ, p.Prime → p∣D → ℓ^a∣p-1 := by
  by_cases d : ℓ∣B
  · obtain ⟨D,e⟩ := d
    refine ⟨D,⟨ℓ,e.trans (mul_comm _ _)⟩,e.le,?_⟩
    intro p hp dp
    apply r p hp (dp.trans ⟨ℓ,e.trans (mul_comm _ _)⟩)
    rintro rfl
    apply once
    rw [pow_two,e]
    exact mul_dvd_mul_left _ dp
  exact ⟨B,dvd_refl _,Nat.le_mul_of_pos_left _ pr.pos,
    fun p hp dp => r p hp dp (fun eq => d (eq ▸ dp))⟩

end PowerSpacing

open PowerSpacing
open private adjacent from Match.PowerOrder

/-- Each prime power dividing the quotient exponent requires a large
divisor of every neighbour supported on primes in the progression 1
modulo that prime power. -/
theorem match_orbit_layer {x y i k w j ℓ a : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (pr : ℓ.Prime) (ap : 0<a) (dv : ℓ^a∣j) :
    ∃ D : ℕ, D∣x+k ∧ x+1<2^79*(ℓ*D)^5 ∧
      (2^211≤x+1 → highPart (x+1) (y+1)<ℓ*D) ∧
      ∀ p : ℕ, p.Prime → p∣D → ℓ^a∣p-1 := by
  have pos : 1<w^j := by
    by_contra! h
    have u := Nat.mul_le_mul_left (x+i) h
    rw [←v,mul_one] at u
    omega
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e;rw [e,pow_zero] at pos;omega)
  have wp : 1<w := by
    by_contra! h
    have u := Nat.pow_le_pow_left h j
    rw [one_pow] at u
    omega
  obtain ⟨h,eq⟩ := (dvd_pow_self ℓ ap.ne').trans dv
  rw [mul_comm] at eq
  have hp := Nat.pos_of_mul_pos_right (show 0<h*ℓ by omega)
  have per := adjacent lt (div k hk) v adj
  rw [eq] at per dv
  obtain ⟨N,B,prod,sign,once,classes⟩ := split_layer pr dv wp hp per
  have fail : ¬(2^79*B^5≤x+1 ∨ 2^211≤x+1 ∧ B≤highPart (x+1) (y+1)) := by
    intro bound
    obtain ⟨period,minus,_⟩ := match_signed_order lt same div hi hk adj v prod bound
    rcases sign with plus|neg
    · have hle := Nat.le_of_dvd hp ((period h).mp plus)
      have lt' := Nat.mul_lt_mul_of_pos_left pr.one_lt hp
      rw [mul_one] at lt'
      omega
    exact minus h neg
  push Not at fail
  obtain ⟨D,d,e,r⟩ := unramified pr once classes
  exact ⟨D,d.trans ⟨N,prod.trans (mul_comm _ _)⟩,
    fail.1.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)),
    fun h => (fail.2 h).trans_le e,r⟩

#print axioms match_orbit_layer
end ErdosWoods.Three
