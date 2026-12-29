import Three.BeneluxEdgeSieve

/-!
# The compressed gap sieve through 100

Between 51 and 100 the centre equation, the prime gains and the two
surviving opposite primes leave just 51 and 77. Each comes with a
specified prime divisor of the centre.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

private theorem centre_no_residue {X C L H m : ℕ} (low : H ≤ C)
    (first : L*H+1 = X^2) (dvd : m ∣ L*C+1) (hm : 0 < m)
    (bad : ∀ i : Fin m, C*i.val^2%m ≠ (C-H)%m) : False := by
  have id : C*X^2 = H*(L*C+1)+(C-H) := by
    rw [←first]
    nlinarith only [Nat.sub_add_cancel low]
  have mod : C*X^2%m = (C-H)%m := by
    rw [id,Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right dvd H),
      zero_add,Nat.mod_mod]
  apply bad ⟨X%m,Nat.mod_lt _ hm⟩
  change C*(X%m)^2%m = (C-H)%m
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact mod

private theorem centre_37 {X Y L : ℕ} (hx : 0<X) (dv : X ∣ Y)
    (same : X.primeFactors = Y.primeFactors)
    (c : Centre X Y L 1 37) (two : 2 ∣ X) (three : ¬3 ∣ X) : False := by
  have g := Nat.gcd_eq_left dv
  have f : L*1+1=X^2 := by
    apply Nat.eq_of_mul_eq_mul_left hx
    have a := c.first
    rw [g] at a
    nlinarith only [a]
  have yx : Y=X*(L*37+1) := by rw [←c.second,g];ring
  have px := Nat.pow_le_pow_left (by omega : 2≤X) 2
  have big : 16 < L*37+1 := by omega
  have highEq : high X Y = L*37+1 := by
    unfold high
    rw [g,yx,Nat.mul_div_cancel_left _ hx]
  have lt : X < Y := by
    rw [yx]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<L*37+1) hx
  have rd := (high_support hx lt same).trans (c.rising_dvd hx)
  rw [highEq,show spread 1 37=2^2*3^2 by decide] at rd
  have power : L*37+1 = 2^(L*37+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp dp
    have dr : p ∣ rad (L*37+1) := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp,dp,by omega⟩)
    rcases hp.dvd_mul.mp (dr.trans rd) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
    subst p
    have py : 3 ∣ Y := by rw [yx];exact dvd_mul_of_dvd_right dp _
    exact False.elim (three (Nat.dvd_of_mem_primeFactors (same.symm.subset
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,py,by omega⟩))))
  have n : 5 ≤ (L*37+1).primeFactorsList.length := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0<2) (show (L*37+1).primeFactorsList.length ≤ 4 by omega)
    omega
  have d : 32 ∣ L*37+1 := by rw [power];exact pow_dvd_pow _ n
  exact centre_no_residue (by decide) f d (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem gap_sieve_next {X Y L H C s : ℕ} (hx : 0 < X) (dv : X ∣ Y)
    (cent : Centre X Y L H C) (jump : Jump X Y (spread H C)) (cp : 0 < C)
    (side : (H=1 ∧ s=2*C ∧ 19 ≤ C) ∨ (H=2 ∧ s=C ∧ Odd X))
    (pr : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ X ∧ ¬v ∣ X) (same : X.primeFactors = Y.primeFactors) :
    (s=51 ∧ 7 ∣ X) ∨ (s=77 ∧ 5 ∣ X) ∨ 101 ≤ s := by
  by_cases hi : 101 ≤ s
  · exact .inr (.inr hi)
  have low := gap_sieve hx dv cent jump cp side pr
  obtain ⟨u,v,hu,hv,ne,du,dv',nu,nv⟩ := pr
  have block {d q n : ℕ} (dx : d ∣ X) (hq : q.Prime) (ds : s+1 ∣ d*q^n) : False := by
    have unique {r : ℕ} (hr : r.Prime) (dr : r ∣ s+1) (nr : ¬r ∣ X) : r=q := by
      rcases hr.dvd_mul.mp (dr.trans ds) with h|h
      · exact False.elim (nr (h.trans dx))
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
    exact ne ((unique hu du nu).trans (unique hv dv' nv).symm)
  obtain ⟨p,hp,dx,up,val⟩ := jump
  have pos := hp.factorization_pos_of_dvd hx.ne' dx
  have hc : H < C := by rcases side with h|h <;> omega
  rw [show spread H C=C-H by unfold spread;omega] at val
  have d := (hp.pow_dvd_iff_le_factorization (by omega : C-H≠0)).mpr
    (show 2 ≤ (C-H).factorization p by omega)
  have bound := Nat.le_of_dvd (by omega : 0<C-H) d
  have cap : p<10 := by
    by_contra! e
    have := Nat.pow_le_pow_left e 2
    rcases side with h|h <;> omega
  have primes : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    revert hp
    interval_cases p <;> decide
  have g := Nat.gcd_eq_left dv
  have f : L*H+1=X^2 := by
    apply Nat.eq_of_mul_eq_mul_left hx
    have a := cent.first
    rw [g] at a
    nlinarith only [a]
  have py : Y=X*(L*C+1) := by rw [←cent.second,g];ring
  have e := congrArg (fun n : ℕ => n.factorization p) py
  rw [Nat.factorization_mul hx.ne' (by positivity),Finsupp.add_apply] at e
  have mul (k : ℕ) (hk : k ≤ 3*X.factorization p+1) : p^k ∣ L*C+1 :=
    (hp.pow_dvd_iff_le_factorization (by positivity : L*C+1 ≠ 0)).mpr (by omega)
  rcases side with ⟨rfl,es,_⟩|⟨rfl,es,odd⟩ <;> subst s
  · exfalso
    rcases primes with rfl|rfl|rfl|rfl <;> norm_num at d
    · have cases : C=29 ∨ C=33 ∨ C=37 ∨ C=41 ∨ C=45 ∨ C=49 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
      · exact block (n:=1) (one_dvd _) (by decide : Nat.Prime 59) (by decide)
      · exact block (n:=1) (one_dvd _) (by decide : Nat.Prime 67) (by decide)
      · exact centre_37 hx dv same cent dx (fun t => block (n:=2) t
          (by decide : Nat.Prime 5) (by decide))
      · exact block (n:=1) (one_dvd _) (by decide : Nat.Prime 83) (by decide)
      · exact centre_no_residue (by decide) f (mul 4 (by omega)) (by decide) (by decide)
      · rw [show 49-1=2^4*3 by decide,Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
          hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)] at val
        exact centre_no_residue (by decide) f (mul 6 (by omega)) (by decide) (by decide)
    · rcases (show C=28 ∨ C=37 ∨ C=46 by omega) with rfl|rfl|rfl
      · exact block (n:=1) dx (by decide : Nat.Prime 19) (by decide)
      · exact block (n:=2) dx (by decide : Nat.Prime 5) (by decide)
      · exact block (n:=1) dx (by decide : Nat.Prime 31) (by decide)
    · have e26 : C=26 := by omega
      subst C
      exact block (n:=1) (one_dvd _) (by decide : Nat.Prime 53) (by decide)
    · have e50 : C=50 := by omega
      subst C
      exact block (n:=1) (one_dvd _) (by decide : Nat.Prime 101) (by decide)
  · rcases primes with rfl|rfl|rfl|rfl <;> norm_num at d
    · rw [Nat.odd_iff] at odd
      omega
    · exfalso
      have cases : C=56 ∨ C=65 ∨ C=74 ∨ C=83 ∨ C=92 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl
      · exact block (n:=1) dx (by decide : Nat.Prime 19) (by decide)
      · exact centre_no_residue (by decide) f (mul 3 (by omega)) (by decide) (by decide)
      · exact block (n:=2) dx (by decide : Nat.Prime 5) (by decide)
      · rw [show 83-2=3^4 by decide,Nat.factorization_pow,Finsupp.smul_apply,
          smul_eq_mul,hp.factorization_self] at val
        exact centre_no_residue (by decide) f (mul 5 (by omega)) (by decide) (by decide)
      · exact block (n:=1) dx (by decide : Nat.Prime 31) (by decide)
    · rcases (show C=52 ∨ C=77 by omega) with rfl|rfl
      · exact False.elim (block (n:=1) (one_dvd _) (by decide : Nat.Prime 53) (by decide))
      · exact .inr (.inl ⟨rfl,dx⟩)
    · rcases (show C=51 ∨ C=100 by omega) with rfl|rfl
      · exact .inl ⟨rfl,dx⟩
      · exact False.elim (block (n:=1) (one_dvd _) (by decide : Nat.Prime 101) (by decide))

#print axioms gap_sieve_next
end ErdosWoods.Three.Benelux.Descent
