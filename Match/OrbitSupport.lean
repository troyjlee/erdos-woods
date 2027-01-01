import Match.OrbitWitness

/-!
# Recovering the signed order after removal of repeated prime factors

It suffices to retain every prime once, and two twice if it occurs at
least twice. A smaller period on this reduced support would remove an
entire prime layer up to at most one copy of the exponent prime. The
remaining divisor is still large enough for the signed order theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ErdosWoods.Three
namespace PowerSpacing
open private factor_period from Three.BeneluxConcentratedOrderSplit
open private single from Match.OrbitLayer

private theorem small_if_single {ℓ b : ℕ} (pr : ℓ.Prime)
    (once : ¬ℓ^2∣b) (supp : ∀ r : ℕ, r.Prime → r∣b → r=ℓ) : b≤ℓ := by
  by_contra! big
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd (show b≠1 by have := pr.two_le;omega)
  rw [supp r hr d] at d
  obtain ⟨t,e⟩ := d
  have ne : t≠1 := by intro h;rw [h,mul_one] at e;omega
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd ne
  rw [supp p hp (dp.trans ⟨ℓ,e.trans (mul_comm _ _)⟩)] at dp
  apply once
  rw [pow_two,e]
  exact mul_dvd_mul_left _ dp

private theorem reduce_layer {n M z ℓ : ℕ} (pr : ℓ.Prime) (big : 1<z)
    (m : ∀ r : ℕ, r.Prime → r∣n → r∣M) (four : 4∣n → 4∣M)
    (full : z^ℓ ≡ 1 [MOD n]) (short : z ≡ 1 [MOD M]) :
    ∃ A B : ℕ, n=A*B ∧ B≤ℓ ∧ z ≡ 1 [MOD A] := by
  obtain ⟨t,e,g⟩ := factor_period big ℓ
  have d := (Nat.modEq_iff_dvd' (Nat.pow_pos big.pos)).mp full.symm
  rw [e,Nat.add_sub_cancel] at d
  obtain ⟨A,B,da,db,eq⟩ := Nat.dvd_mul.mp d
  have sm := (Nat.modEq_iff_dvd' big.le).mp short.symm
  refine ⟨A,B,eq.symm,small_if_single pr ?_ ?_,((Nat.modEq_iff_dvd' big.le).mpr da).symm⟩
  · intro hit
    by_cases two : ℓ=2
    · subst ℓ
      have h := (four (hit.trans ⟨A,eq.symm.trans (mul_comm _ _)⟩)).trans sm
      have et : t=z+1 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0<z-1 by omega)
        rw [mul_comm _ (z+1),←Nat.sq_sub_sq _ 1,one_pow,e,Nat.add_sub_cancel]
      have ht := hit.trans db
      omega
    exact single pr two big e (hit.trans db)
  intro r hr rd
  have rM := m r hr (rd.trans ⟨A,eq.symm.trans (mul_comm _ _)⟩)
  exact (Nat.prime_dvd_prime_iff_eq hr pr).mp ((g.dvd_iff (rM.trans sm)).mp (rd.trans db))

private theorem reduce_minus {n M z : ℕ} (big : 1<z)
    (m : ∀ r : ℕ, r.Prime → r∣n → r∣M) (four : 4∣n → 4∣M)
    (full : z^2 ≡ 1 [MOD n]) (short : M∣z+1) :
    ∃ A B : ℕ, n=A*B ∧ B≤2 ∧ A∣z+1 := by
  have d := (Nat.modEq_iff_dvd' (Nat.pow_pos big.pos)).mp full.symm
  change n∣z^2-1 at d
  rw [←one_pow 2,Nat.sq_sub_sq] at d
  obtain ⟨A,B,da,db,eq⟩ := Nat.dvd_mul.mp d
  have dn : B∣n := ⟨A,eq.symm.trans (mul_comm _ _)⟩
  refine ⟨A,B,eq.symm,small_if_single Nat.prime_two ?_ ?_,da⟩
  · intro d4
    have := (four (d4.trans dn)).trans short
    have := d4.trans db
    omega
  intro r hr rd
  have hit : r∣2 := by
    rw [show 2=z+1-(z-1) by omega]
    exact Nat.dvd_sub ((m _ hr (rd.trans dn)).trans short) (rd.trans db)
  exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hit

end PowerSpacing

open PowerSpacing

/-- The positive and signed periods survive on any divisor containing
the radical and retaining a factor four whenever present. -/
theorem match_orbit_support {x y i k w j M : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (high : 2^122≤x+1) (sub : M∣x+k)
    (m : ∀ r : ℕ, r.Prime → r∣x+k → r∣M) (four : 4∣x+k → 4∣M) :
    (∀ d : ℕ, w^d ≡ 1 [MOD M] ↔ j∣d) ∧ (∀ d : ℕ, ¬M∣w^d+1) ∧ 2*j∣M.totient := by
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e;rw [e,pow_zero,mul_one] at v;omega)
  have wp : 1<w := by
    by_contra! h
    have u := Nat.mul_le_mul_left (x+i) (Nat.pow_le_pow_left h j)
    rw [←v,one_pow,mul_one] at u
    omega
  have mp := Nat.pos_of_dvd_of_pos sub (show 0<x+k by omega)
  have big : 2<M := by
    by_contra! low
    have := small_if_single (b:=x+k) Nat.prime_two
      (fun d => (Nat.le_of_dvd mp (four d)).not_gt (by omega))
      (fun r hr d => Nat.le_antisymm ((Nat.le_of_dvd mp (m r hr d)).trans low) hr.two_le)
    omega
  have full := (match_signed_order (N:=x+k) (B:=1) lt same div hi hk adj v
    (by simp) (.inl (by simp;omega))).1 j |>.mpr (dvd_refl _)
  have ord : ∀ d : ℕ, w^d ≡ 1 [MOD M] ↔ j∣d := by
    let t := orderOf (w : ZMod M)
    have iff (d : ℕ) : w^d ≡ 1 [MOD M] ↔ t∣d := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      exact orderOf_dvd_iff_pow_eq_one.symm
    obtain ⟨b,eq⟩ := (iff _).mp (full.of_dvd sub)
    have one : b=1 := by
      by_contra ne
      obtain ⟨ℓ,pr,a,ba⟩ := Nat.exists_prime_and_dvd ne
      let h := t*a
      have e : j=h*ℓ := by unfold h;rw [eq,ba];ring
      have hp := Nat.pos_of_mul_pos_right (show 0<h*ℓ by omega)
      have short := (iff h).mpr (show t∣h from dvd_mul_right _ _)
      have cycle := full
      rw [e,pow_mul] at cycle
      obtain ⟨A,B,f,le,z⟩ := reduce_layer pr (Nat.one_lt_pow hp.ne' wp) m four cycle short
      have hj : h<j := by
        have := Nat.mul_lt_mul_of_pos_left pr.one_lt hp
        rwa [mul_one,←e] at this
      have small : 2^79*B^5≤x+1 := by
        have lj : ℓ≤j := by rw [e];exact Nat.le_mul_of_pos_left _ hp
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le.trans lj) _)).trans
          (exponent_cost lt same hi v high)
      have dvd := ((match_signed_order lt same div hi hk adj v f (.inl small)).1 h).mp z
      exact hj.not_ge (Nat.le_of_dvd hp dvd)
    rw [one,mul_one] at eq
    simpa only [eq] using iff
  have minus : ∀ d : ℕ, ¬M∣w^d+1 := by
    apply no_minus_power big jp ord
    intro h e hit
    have hp : 0<h := by omega
    rw [e,pow_mul] at full
    obtain ⟨A,B,f,le,z⟩ := reduce_minus (Nat.one_lt_pow hp.ne' wp) m four full hit
    have small : 2^79*B^5≤x+1 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)).trans
      ((by decide : (2:ℕ)^79*2^5≤2^122).trans high)
    exact (match_signed_order lt same div hi hk adj v f (.inl small)).2.1 h z
  exact ⟨ord,minus,twice_totient mp jp ord minus⟩

#print axioms match_orbit_support
end ErdosWoods.Three
