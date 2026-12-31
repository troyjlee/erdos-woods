import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Odd prime powers adjacent to a power of two

For odd n the difference rⁿ−r is divisible by both 2(r−1)
and 2(r+1). A proper divisor of a power of two still divides
that power after doubling, contradicting these congruences.
For even n the difference of squares leaves only 9 and 8.
-/

set_option autoImplicit false
namespace ErdosWoods.Three

private theorem not_half_residue {a k : ℕ} (pos : 0<a) (lt : a<2^k)
    (d : 2*a∣2^k-a) : False := by
  have hit : a∣2^k := by
    have e := Nat.dvd_add ((dvd_mul_left a 2).trans d) (dvd_refl a)
    rwa [Nat.sub_add_cancel lt.le] at e
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hit
  have twice : 2*a∣2^k := by
    rw [hi,mul_comm,←pow_succ]
    rw [hi] at lt
    exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt)
  have e := Nat.dvd_sub twice d
  rw [show 2^k-(2^k-a)=a by omega] at e
  have := Nat.le_of_dvd pos e
  omega

private theorem square_adjacent {a k : ℕ} (ha : 3≤a) (eq : a^2=2^k+1) :
    a=3 ∧ k=3 := by
  have product : (a-1)*(a+1)=2^k := by
    have t := congrArg (fun u => u*(a+1)) (show a-1+1=a by omega)
    linarith only [eq,t]
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (product ▸ dvd_mul_right (a-1) (a+1) : a-1∣2^k)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (product ▸ dvd_mul_left (a+1) (a-1) : a+1∣2^k)
  have d : a-1∣a+1 := by
    rw [hi,hj]
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega))
  have t := Nat.dvd_sub d (dvd_refl (a-1))
  rw [show a+1-(a-1)=2 by omega] at t
  have := Nat.le_of_dvd (by decide : 0<2) t
  have e : a=3 := by omega
  refine ⟨e,Nat.pow_right_injective (by decide : 2≤2) ?_⟩
  rw [e] at eq
  change 2^k=2^3
  omega

theorem adjacent_odd {r n k : ℕ} (hr : r.Prime) (ne : r≠2) (np : 0<n) (kp : 0<k)
    (adj : r^n=2^k+1 ∨ r^n+1=2^k) :
    n=1 ∨ r=3 ∧ n=2 ∧ k=3 := by
  have odd : r%2=1 := by
    by_contra! bad
    have d := dvd_pow_self 2 kp.ne'
    have e := (show 2∣r by omega).trans (dvd_pow_self r np.ne')
    omega
  have low : 3≤r := lt_of_le_of_ne hr.two_le ne.symm
  have prod : r^2-1=(r-1)*(r+1) := by
    have t := congrArg (fun u => u*(r+1)) (show r-1+1=r by omega)
    have e : r^2=(r-1)*(r+1)+1 := by linarith only [t]
    omega
  have sq {d : ℕ} (h : d∣(r-1)*(r+1)) : 1 ≡ r^2 [MOD d] := by
    rw [Nat.modEq_iff_dvd' (Nat.pow_pos hr.pos),prod]
    exact h
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · have mp : 1≤m := by omega
    have big := low.trans (Nat.le_self_pow (by omega : m≠0) r)
    rcases adj with h|h
    · rw [show n=m*2 by omega,pow_mul] at h
      obtain ⟨e,hk⟩ := square_adjacent big h
      have er : r=3 := by have := Nat.le_self_pow (by omega : m≠0) r; omega
      have em := Nat.pow_right_injective hr.two_le
        (show r^m=r^1 by rw [pow_one,e,er])
      exact .inr ⟨er,by omega,hk⟩
    have e := (sq (Nat.mul_dvd_mul (by omega : 2∣r-1) (by omega : 2∣r+1))).pow m
    rw [one_pow,←pow_mul,show 2*m=n by omega] at e
    have t := (Nat.modEq_iff_dvd' (Nat.pow_pos hr.pos)).mp e
    have := Nat.le_self_pow np.ne' r
    exact (not_half_residue (by decide : 0<2) (by omega : 2<2^k)
      (by rwa [show 2^k-2=r^n-1 by omega])).elim
  by_cases hn : n=1
  · exact .inl hn
  have big : r<r^n := by
    simpa using Nat.pow_lt_pow_right hr.one_lt (by omega : 1<n)
  have diff {d : ℕ} (h : d∣(r-1)*(r+1)) : d∣r^n-r := by
    have e := ((sq h).pow m).mul_right r
    rw [one_pow,one_mul,←pow_mul,←pow_succ,show 2*m+1=n by omega] at e
    exact (Nat.modEq_iff_dvd' big.le).mp e
  exfalso
  rcases adj with h|h
  · apply not_half_residue (by omega : 0<r-1) (by omega : r-1<2^k)
    rw [show 2^k-(r-1)=r^n-r by omega,mul_comm 2]
    exact diff (Nat.mul_dvd_mul (dvd_refl _) (by omega))
  apply not_half_residue (by omega : 0<r+1) (by omega : r+1<2^k)
  rw [show 2^k-(r+1)=r^n-r by omega]
  exact diff (Nat.mul_dvd_mul (by omega) (dvd_refl _))

#print axioms adjacent_odd
end ErdosWoods.Three
