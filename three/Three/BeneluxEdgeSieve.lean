import Three.BeneluxEdgeBounds

/-!
# The compressed gap sieve

Two distinct primes outside the centre must survive in s+1. Below 51,
the exact doubled valuation at the centre leaves at most one such prime.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem gap_sieve {X Y L H C s : ℕ} (hx : 0 < X) (dv : X ∣ Y)
    (cent : Centre X Y L H C) (jump : Jump X Y (spread H C)) (cp : 0 < C)
    (side : (H=1 ∧ s=2*C ∧ 19 ≤ C) ∨ (H=2 ∧ s=C ∧ Odd X))
    (pr : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ X ∧ ¬v ∣ X) : 51 ≤ s := by
  by_contra! small
  obtain ⟨u,v,hu,hv,ne,du,dv',nu,nv⟩ := pr
  -- A product of a divisor of X and one prime power cannot cover s+1.
  have block {d q n : ℕ} (dx : d ∣ X) (hq : q.Prime) (ds : s+1 ∣ d*q^n) : False := by
    have unique {r : ℕ} (hr : r.Prime) (dr : r ∣ s+1) (nr : ¬r ∣ X) : r=q := by
      rcases hr.dvd_mul.mp (dr.trans ds) with h|h
      · exact False.elim (nr (h.trans dx))
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
    exact ne ((unique hu du nu).trans (unique hv dv' nv).symm)
  have skip (h : H=2) (odd : Odd X) (lo : 27 ≤ C) : 38 ≤ C := by
    subst H
    exact cent.thirty_eight hx dv jump odd lo
  obtain ⟨p,hp,dx,_,val⟩ := jump
  have pos := hp.factorization_pos_of_dvd hx.ne' dx
  have sd : 0 < spread H C := by
    by_contra! h
    rw [show spread H C=0 by omega,Nat.factorization_zero] at val
    simp at val
    omega
  have d := (hp.pow_dvd_iff_le_factorization sd.ne').mpr
    (show 2 ≤ (spread H C).factorization p by omega)
  have bound := Nat.le_of_dvd sd d
  have p2 := hp.two_le
  have n4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  rcases side with ⟨rfl,rfl,lo⟩|⟨rfl,es,odd⟩
  · rw [show spread 1 C=C-1 by unfold spread;omega] at d bound val
    have p5 : p < 5 := by
      by_contra! e
      have := Nat.pow_le_pow_left e 2
      omega
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · norm_num at d
      rcases (show C=21 ∨ C=25 by omega) with rfl|rfl
      · exact block (n:=1) (one_dvd _) (by decide : Nat.Prime 43) (by decide)
      have e : (25-1:ℕ)=2^3*3 := by decide
      rw [e,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)] at val
      omega
    · norm_num at d
      have e : C=19 := by omega
      subst C
      exact block (n:=1) dx (by decide : Nat.Prime 13) (by decide)
  · subst s
    have cut := skip rfl odd
    have xo := Nat.odd_iff.mp odd
    have n2 : p ≠ 2 := by rintro rfl; omega
    have n6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hp
    have first := Nat.pow_le_pow_left p2 2
    have lo : 3 ≤ C := by unfold spread at bound; omega
    rw [show spread 2 C = C-2 by unfold spread;omega] at d bound
    have p7 : p < 7 := by
      by_contra! e
      have := Nat.pow_le_pow_left e 2
      omega
    have three : p=3 := by
      by_contra! e
      have five : p=5 := by omega
      rw [five] at d
      norm_num at d
      have := cut (by omega)
      omega
    subst p
    norm_num at d
    have cases : C=11 ∨ C=20 ∨ C=38 ∨ C=47 := by
      by_cases h : 27 ≤ C
      · have := cut h
        omega
      omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact block (n:=2) dx Nat.prime_two (by decide)
    · exact block (n:=1) dx (by decide : Nat.Prime 7) (by decide)
    · exact block (n:=1) dx (by decide : Nat.Prime 13) (by decide)
    · exact block (n:=4) dx Nat.prime_two (by decide)

#print axioms gap_sieve
end ErdosWoods.Three.Benelux.Descent
