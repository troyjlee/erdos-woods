import Three.BeneluxEdgeResidue

/-!
# The next compressed gap intervals

At a prime p witnessing a jump, p² divides s−2. When p=2 the difference
is divisible by eight and s=194 is excluded by the exact valuation at 2.
Enumerate the remaining candidates and look for a divisor of s·p·q at
which the prescribed square fails. The test allows composite q coprime
to d, so it only needs the elementary divisibility filters.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

private def obstruction (s p d q : ℕ) : Bool :=
  [3,5,7,11,13,17,73,97,101,149].any fun m =>
    decide (m ∣ s*p*q) &&
      (List.range m).all fun z => decide ((2*d*z^2)%m ≠ 2%m)

private def checkQ (s p d q : ℕ) : Bool :=
  if 1<q ∧ q ∣ s+1 ∧ ¬p ∣ q ∧ q.gcd d=1 then obstruction s p d q else true

private def checkD (s p d : ℕ) : Bool :=
  if 1<d ∧ d ∣ s+1 ∧ ¬p ∣ d ∧ ¬4 ∣ d ∧ ¬9 ∣ d ∧ ¬25 ∣ d ∧
      ¬49 ∣ d ∧ ¬121 ∣ d ∧ ¬169 ∣ d then
    (List.range (s+2)).all (checkQ s p d)
  else true

private def checkP (s p : ℕ) : Bool :=
  if p^2 ∣ s-2 ∧ (p=2 → 8 ∣ s-2 ∧ s ≠ 194) then
    (List.range (s+1)).all (checkD s p)
  else true

private def checkS (s : ℕ) : Bool :=
  if s=170 ∨ s=171 then true else [2,3,5,7,11,13].all (checkP s)

private theorem checked : (List.range 94).all (fun i => checkS (124+i)) = true := by
  decide +kernel

private theorem no_residue {s X p d q z : ℕ} (px : p ∣ X)
    (mod : 2*d*z^2 ≡ 2 [MOD s*X*q]) (hit : obstruction s p d q = true) : False := by
  obtain ⟨m,mem,test⟩ := List.any_eq_true.mp hit
  rw [Bool.and_eq_true] at test
  obtain ⟨dv,reject⟩ := test
  have pos : 0<m := by simp at mem;omega
  have md := (of_decide_eq_true dv).trans (mul_dvd_mul (mul_dvd_mul (dvd_refl s) px) (dvd_refl q))
  have red := mod.of_dvd md
  have no := of_decide_eq_true (List.all_eq_true.mp reject (z%m)
    (List.mem_range.mpr (Nat.mod_lt _ pos)))
  apply no
  rw [Nat.mul_mod,Nat.pow_mod,Nat.mod_mod,←Nat.pow_mod,←Nat.mul_mod]
  exact red

private theorem reject {s X p d q z : ℕ} (px : p ∣ X) (hp : p.Prime)
    (lo : 1<d) (hi : d<s+1) (sq : Squarefree d) (dd : d ∣ s+1) (cop : d.Coprime X)
    (hq : q.Prime) (dq : q ∣ s+1) (nx : ¬q ∣ X) (nd : ¬q ∣ d)
    (mod : 2*d*z^2 ≡ 2 [MOD s*X*q])
    (ps : p^2 ∣ s-2) (two : p=2 → 8 ∣ s-2 ∧ s ≠ 194)
    (test : checkP s p = true) : False := by
  have pd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (cop.symm.of_dvd_left px)
  have pq : ¬p ∣ q := fun t => nx (((Nat.prime_dvd_prime_iff_eq hp hq).mp t) ▸ px)
  have avoid (n : ℕ) (big : 1<n) : ¬n*n ∣ d :=
    fun h => big.ne' (Nat.isUnit_iff.mp (sq n h))
  rw [checkP,ite_eq_left ⟨ps,two⟩] at test
  have td := List.all_eq_true.mp test d (List.mem_range.mpr hi)
  rw [checkD,ite_eq_left ⟨lo,dd,pd,avoid 2 (by decide),avoid 3 (by decide),avoid 5 (by decide),
    avoid 7 (by decide),avoid 11 (by decide),avoid 13 (by decide)⟩] at td
  have qs := Nat.le_of_dvd (Nat.succ_pos _) dq
  have tq := List.all_eq_true.mp td q (List.mem_range.mpr (by omega))
  rw [checkQ,ite_eq_left ⟨hq.one_lt,dq,pq,hq.coprime_iff_not_dvd.mpr nd⟩] at tq
  exact no_residue px mod tq

theorem residue_range {X Y H C s : ℕ} (hx : 0 < X)
    (jump : Jump X Y (spread H C))
    (side : (H=1 ∧ s=2*C ∧ 19 ≤ C) ∨ (H=2 ∧ s=C ∧ Odd X))
    (low : 124 ≤ s)
    (res : ∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime X ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ X ∧ ¬q ∣ d ∧ 2*d*z^2 ≡ 2 [MOD s*X*q]) :
    s=170 ∨ s=171 ∨ 218 ≤ s := by
  by_contra! hi
  obtain ⟨p,hp,px,_,val⟩ := jump
  have pos := hp.factorization_pos_of_dvd hx.ne' px
  have hc : H < C := by rcases side with h|h <;> omega
  rw [show spread H C=C-H by unfold spread;omega] at val
  have d := (hp.pow_dvd_iff_le_factorization (by omega : C-H≠0)).mpr
    (show 2 ≤ (C-H).factorization p by omega)
  have ps : p^2 ∣ s-2 := by
    rcases side with ⟨rfl,h,_⟩|⟨rfl,h,_⟩
    · rw [show s-2=2*(C-1) by omega]
      exact dvd_mul_of_dvd_right d _
    · rwa [h]
  have two : p=2 → 8 ∣ s-2 ∧ s ≠ 194 := by
    intro e
    subst p
    rcases side with ⟨rfl,h,_⟩|⟨_,_,odd⟩
    · norm_num at d
      refine ⟨by omega,?_⟩
      intro eq
      rw [show C-1=2^5*3 by omega,Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)] at val
      omega
    · rw [Nat.odd_iff] at odd
      omega
  have cap : p < 15 := by
    by_contra! e
    have := (Nat.pow_le_pow_left e 2).trans (Nat.le_of_dvd (by omega : 0<s-2) ps)
    omega
  have primes : p ∈ ([2,3,5,7,11,13] : List ℕ) := by
    revert hp
    interval_cases p <;> decide
  have test := List.all_eq_true.mp checked (s-124) (List.mem_range.mpr (by omega))
  change checkS (124+(s-124)) = true at test
  rw [show 124+(s-124)=s by omega, checkS,ite_eq_right (by omega : ¬(s=170 ∨ s=171))] at test
  obtain ⟨d,z,q,lo,up,sq,dd,co,hq,dq,nx,nd,mod⟩ := res
  exact reject px hp lo up sq dd co hq dq nx nd mod ps two (List.all_eq_true.mp test p primes)

/-- Positional interface matching the previous cutoff. The strengthened
witness already supplies the necessary distinct prime condition. -/
theorem residue_cutoff_next {X Y H C s : ℕ} (hx : 0 < X)
    (jump : Jump X Y (spread H C))
    (side : (H=1 ∧ s=2*C ∧ 19 ≤ C) ∨ (H=2 ∧ s=C ∧ Odd X))
    (_pr : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ u ∣ s+1 ∧ v ∣ s+1 ∧
      ¬u ∣ X ∧ ¬v ∣ X) (low : 124 ≤ s)
    (res : ∃ d z q : ℕ, 1 < d ∧ d < s+1 ∧ Squarefree d ∧ d ∣ s+1 ∧ d.Coprime X ∧
      q.Prime ∧ q ∣ s+1 ∧ ¬q ∣ X ∧ ¬q ∣ d ∧ 2*d*z^2 ≡ 2 [MOD s*X*q]) : 170 ≤ s := by
  have := residue_range hx jump side low res
  omega

#print axioms residue_range
#print axioms residue_cutoff_next
end ErdosWoods.Three.Benelux.Descent
