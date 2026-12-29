import Three.BeneluxEdgeSieveNext

/-!
# A residue condition on the compressed gaps from 101 to 121

Only 101 and 119 survive the prime and valuation conditions.
In both cases 3 divides the centre, so the squarefree witness cannot
contain 3. The remaining possible witnesses fail a square test modulo
3, 7 or 101.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

private theorem reject_mod {d z m : ℕ} (hm : 0<m)
    (res : 2*d*z^2 ≡ 2 [MOD m])
    (no : ∀ i : Fin m, (2*d*i.val^2)%m ≠ 2%m) : False := by
  apply no ⟨z%m,Nat.mod_lt _ hm⟩
  change 2*d*(z%m)^2%m = 2%m
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact res

set_option maxRecDepth 4096 in
private theorem reject_gap {s X : ℕ} (three : 3 ∣ X) (pair : s=101 ∨ s=119)
    (res : ∃ d z : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime X ∧
      2*d*z^2 ≡ 2 [MOD s*X]) : False := by
  obtain ⟨d,z,lo,hi,sq,dv,co,mod⟩ := res
  have n3 := Nat.prime_three.coprime_iff_not_dvd.mp (co.symm.of_dvd_left three)
  have n4 : ¬ 4 ∣ d := fun h => (by decide : (2:ℕ) ≠ 1) (Nat.isUnit_iff.mp (sq 2 h))
  have m3 := mod.of_dvd (dvd_mul_of_dvd_right three s)
  rcases pair with rfl|rfl
  · have table : ∀ i : Fin 102, 1 < i.val → i.val ∣ 102 → ¬3 ∣ i.val →
        i.val=2 ∨ i.val=17 ∨ i.val=34 := by decide
    have choices : d=2 ∨ d=17 ∨ d=34 := table ⟨d,hi⟩ lo dv n3
    rcases choices with rfl|rfl|rfl
    · exact reject_mod (by decide) m3 (by decide)
    · exact reject_mod (by decide) m3 (by decide)
    · exact reject_mod (by decide) (mod.of_dvd (dvd_mul_right 101 X)) (by decide)
  · have table : ∀ i : Fin 120, 1 < i.val → i.val ∣ 120 → ¬3 ∣ i.val → ¬4 ∣ i.val →
        i.val=2 ∨ i.val=5 ∨ i.val=10 := by decide
    have choices : d=2 ∨ d=5 ∨ d=10 := table ⟨d,hi⟩ lo dv n3 n4
    rcases choices with rfl|rfl|rfl
    · exact reject_mod (by decide) m3 (by decide)
    · exact reject_mod (by decide) m3 (by decide)
    · exact reject_mod (by decide)
        (mod.of_dvd (dvd_mul_of_dvd_left (by decide : 7 ∣ 119) X)) (by decide)

/-- In this range the prime and jump conditions suffice alongside the
squarefree witness. No further use of equality of supports is needed. -/
theorem residue_cutoff {X Y H C s : ℕ} (hx : 0 < X)
    (jump : Jump X Y (spread H C))
    (side : (H=1 ∧ s=2*C ∧ 19 ≤ C) ∨ (H=2 ∧ s=C ∧ Odd X))
    (pr : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ X ∧ ¬v ∣ X) (low : 101 ≤ s)
    (res : ∃ d z : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime X ∧
      2*d*z^2 ≡ 2 [MOD s*X]) : 122 ≤ s := by
  by_contra! hi
  obtain ⟨u,v,hu,hv,ne,du,dv,nu,nv⟩ := pr
  have block {d q : ℕ} (dx : d ∣ X) (hq : q.Prime) (ds : s+1 ∣ d*q) : False := by
    have unique {r : ℕ} (hr : r.Prime) (dr : r ∣ s+1) (nr : ¬r ∣ X) : r=q := by
      rcases hr.dvd_mul.mp (dr.trans ds) with h|h
      · exact False.elim (nr (h.trans dx))
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    exact ne ((unique hu du nu).trans (unique hv dv nv).symm)
  obtain ⟨p,hp,dx,_,val⟩ := jump
  have pos := hp.factorization_pos_of_dvd hx.ne' dx
  have hc : H < C := by rcases side with h|h <;> omega
  rw [show spread H C=C-H by unfold spread;omega] at val
  have d := (hp.pow_dvd_iff_le_factorization (by omega : C-H≠0)).mpr
    (show 2 ≤ (C-H).factorization p by omega)
  have bound := Nat.le_of_dvd (by omega : 0<C-H) d
  have cap : p < 11 := by
    by_contra! e
    have := Nat.pow_le_pow_left e 2
    rcases side with h|h <;> omega
  have primes : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    revert hp
    interval_cases p <;> decide
  rcases side with ⟨rfl,es,_⟩|⟨rfl,es,odd⟩ <;> subst s
  · rcases primes with rfl|rfl|rfl|rfl <;> norm_num at d
    · rcases (show C=53 ∨ C=57 by omega) with rfl|rfl
      · exact block (one_dvd _) (by decide : Nat.Prime 107) (by decide)
      · rw [show 57-1=2^3*7 by decide,Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
          hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 7)] at val
        omega
    · have e : C=55 := by omega
      subst C
      exact block dx (by decide : Nat.Prime 37) (by decide)
    · have e : C=51 := by omega
      subst C
      exact block (one_dvd _) (by decide : Nat.Prime 103) (by decide)
    · omega
  · rcases primes with rfl|rfl|rfl|rfl <;> norm_num at d
    · rw [Nat.odd_iff] at odd
      omega
    · by_cases h : C=110
      · subst C
        exact block dx (by decide : Nat.Prime 37) (by decide)
      exact reject_gap dx (by omega) res
    · have e : C=102 := by omega
      subst C
      exact block (one_dvd _) (by decide : Nat.Prime 103) (by decide)
    · omega

/-- Same input order as the preceding sieve, followed by its improved
lower bound and the squarefree residue witness. -/
theorem gap_sieve_residue {X Y L H C s : ℕ} (hx : 0 < X) (_dv : X ∣ Y)
    (_cent : Centre X Y L H C) (jump : Jump X Y (spread H C)) (_cp : 0 < C)
    (side : (H=1 ∧ s=2*C ∧ 19 ≤ C) ∨ (H=2 ∧ s=C ∧ Odd X))
    (pr : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ X ∧ ¬v ∣ X) (_same : X.primeFactors = Y.primeFactors) (low : 101 ≤ s)
    (res : ∃ d z : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime X ∧
      2*d*z^2 ≡ 2 [MOD s*X]) : 122 ≤ s :=
  residue_cutoff hx jump side pr low res

#print axioms gap_sieve_residue
end ErdosWoods.Three.Benelux.Descent
