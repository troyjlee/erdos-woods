import Three.BeneluxEdgeJump
import Three.BeneluxEdgeOdd

/-!
# Separation of the reduced gap from the exterior term

An exterior comparison failure at an odd centre forces the uncompressed
difference to be at least nine times the exterior odd gcd. For the even
centre of a pair with two dividing entries the lower comparison cannot
fail, while the upper requires a factor of at least twelve.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

theorem Jump.nine {x y d : ℕ} (hit : Jump x y d) (odd : Odd x) :
    9 ≤ d := by
  obtain ⟨p,hp,dv,_,eq⟩ := hit
  rw [Nat.odd_iff] at odd
  have px := hp.factorization_pos_of_dvd (by omega : x ≠ 0) dv
  have p9 : 3 ≤ p := by
    have := hp.two_le
    by_contra! low
    rw [show p=2 by omega] at dv
    omega
  have pos : 0 < d := by
    by_contra! n
    rw [show d=0 by omega, Nat.factorization_zero] at eq
    simp at eq
    omega
  exact (Nat.pow_le_pow_left p9 2).trans ((Nat.pow_le_pow_right hp.pos
    (show 2 ≤ d.factorization p by omega)).trans (Nat.le_of_dvd pos (Nat.ordProj_dvd d p)))

theorem odd_plural {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (odd : Odd a)
    (bad : oddGcd a b < upperG a b) :
    ∃ E p q : ℕ, gap a b = (a+2)*E ∧ 13 ≤ E ∧
      p.Prime ∧ p ∣ a+1 ∧ q.Prime ∧ p ≠ q ∧ p^2*q ∣ E-1 := by
  obtain ⟨E,eq,low,p,pr,dp,sq⟩ := odd_failure ha lt left right l r odd bad
  have ex : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ q ∣ E-1 := by
    by_contra! no
    have h : E-1=p^(E-1).primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {q} hp dq =>
        by_contradiction fun n => no q hp (Ne.symm n) dq)
    exact odd_gap_ne ha lt left right l r odd pr (eq.trans (congrArg (fun t => (a+2)*t)
      (show E = 1+p^(E-1).primeFactorsList.length by omega)))
  obtain ⟨q,hq,ne,dq⟩ := ex
  have dv := ((Nat.coprime_primes pr hq).mpr ne).pow_left 2 |>.mul_dvd_of_dvd_of_dvd sq dq
  have nine : 12 ≤ p^2*q := by
    have p2 := pr.two_le
    have q2 := hq.two_le
    by_cases h : p=2
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left p2 2) (by omega : 3≤q)
    exact (by decide : 12 ≤ 3^2*2).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 3≤p) 2) q2)
  have := Nat.le_of_dvd (by omega : 0<E-1) dv
  exact ⟨E,p,q,eq,by omega,pr,dp,hq,ne,dv⟩

private theorem stretch {x d D P t H E : ℕ}
    (dd : H*E=D) (ff : H*t=x) (diff : d ≤ spread (P*t) E) :
    D+d*H ≤ P*x ∨ P*x+d*H ≤ D := by
  have q := Nat.mul_le_mul_left H diff
  unfold spread at q
  rw [mul_add,Nat.mul_sub,Nat.mul_sub,dd,mul_left_comm H P,ff,mul_comm H d] at q
  omega

private theorem large {a b x y H : ℕ} (lt : a < b) (hx : 0<x)
    (bad : oddGcd x y < H) (dvd : H ∣ gap a b) : 1 < gap a b := by
  have h := (oddGcd_coprime (b:=y) hx)
  rw [Nat.coprime_two_right,Nat.odd_iff] at h
  have := Nat.le_of_dvd (gap_pos lt) dvd
  omega

theorem upper_even_distance {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (even : 2 ∣ a) (bad : oddGcd a b < upperG a b) :
    gap a b + 9*upperG a b ≤ base a b*(a+2) ∨
      base a b*(a+2) + 9*upperG a b ≤ gap a b := by
  have big := large lt ha bad ⟨_,(upper_factor a b).symm⟩
  exact stretch (upper_factor a b) (part_mul _ _)
    ((upper_jump ha lt left right l big).nine (by rw [Nat.odd_iff]; omega))

theorem lower_distance {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (r : a+1 ∣ b+1) (bad : oddGcd (a+1) (b+1) < lowerG a b) :
    gap a b + 9*lowerG a b ≤ base a b*(a-1) ∨
      base a b*(a-1) + 9*lowerG a b ≤ gap a b := by
  have odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra ne
    have g : oddGcd (a+1) (b+1) = a+1 := by
      unfold oddGcd
      rw [Nat.gcd_eq_left r,Nat.factorization_eq_zero_of_not_dvd
        (show ¬2 ∣ a+1 by omega),pow_zero,Nat.div_one]
    have h : lowerG a b ≤ a-1 := Nat.le_of_dvd (by omega) (oddGcd_dvd _ _).1
    omega
  have big := large lt (by omega) bad ⟨_,(lower_factor ha lt).symm⟩
  exact stretch (lower_factor ha lt) (part_mul _ _)
    ((lower_jump ha lt left right r big).nine odd)

theorem upper_distance {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (l : a ∣ b) (r : a+1 ∣ b+1) (bad : oddGcd a b < upperG a b) :
    gap a b + 9*upperG a b ≤ a+2 ∨ a+2 + 9*upperG a b ≤ gap a b := by
  by_cases h : 2 ∣ a
  · simpa only [base_of_divides l r (by omega),one_mul] using
      upper_even_distance (by omega) lt left right l h bad
  obtain ⟨E,_,_,eq,lo,_⟩ := odd_plural ha lt left right l r (by rw [Nat.odd_iff];omega) bad
  have t : upperG a b ≤ a+2 := Nat.le_of_dvd (by omega) (oddGcd_dvd _ _).1
  have u := Nat.mul_le_mul_left (a+2) lo
  right
  omega

#print axioms odd_plural
#print axioms upper_distance
#print axioms lower_distance
end ErdosWoods.Three.Benelux.Descent
