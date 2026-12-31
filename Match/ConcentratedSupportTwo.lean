import Match.ConcentratedSupportTripled
import Match.ConcentratedSupportEndpoints

/-!
# Two distinct primes below the valuation threshold

If all but one centre prime had their valuations tripled then,
after removing the full power of that exceptional prime, we could
take the entire remainder as P in the first-row comparison.
A square endpoint quotient then forces an absolute upper bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 3300
namespace ErdosWoods.Three
open ConcentratedSupport

namespace ConcentratedSupport
variable {x y P q a z : ℕ}

theorem tripled_remainder (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (split : x+1=P*q^a) (paid : (x+1)*P^2∣y+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) (pr : q.Prime) :
    x+1<2^3085 := by
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    have l : x∣y := div 0 (by decide)
    rw [e,zero_dvd_iff] at l
    omega)
  have st := Benelux.Shared.dividing_start hx lt same (div 0 (by decide))
    (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨s,lo,gap⟩ := Benelux.Shared.dividing_gap_1155 (by omega) lt same
    (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨tp,hit⟩ := endpoint_unit lt (div 1 (by decide)) form
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at tp;norm_num at tp
  have eq : (z-1)*(z+1)=z^2-1 := by
    have h := congrArg (fun t => t*(z+1)) (Nat.sub_add_cancel zp)
    have e : (z-1)*(z+1)+1=z^2 := by linarith only [h]
    omega
  have d : q^a∣(z-1)*(z+1) := by
    rw [eq]
    exact dvd_trans (split ▸ dvd_mul_left (q^a) P : q^a∣x+1) hit
  obtain ⟨A,B,am,bp,ab⟩ := Nat.dvd_mul.mp d
  have small : A≤2 ∨ B≤2 := by
    obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow pr).mp (ab ▸ dvd_mul_right A B : A∣q^a)
    obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow pr).mp (ab ▸ dvd_mul_left B A : B∣q^a)
    have t : q^(min i j)∣2 := by
      have e := (pow_dvd_pow q (min_le_left i j)).trans (ei ▸ am : q^i∣z-1)
      have f := (pow_dvd_pow q (min_le_right i j)).trans (ej ▸ bp : q^j∣z+1)
      exact (show z+1-(z-1)=2 by omega) ▸ Nat.dvd_sub f e
    have le := Nat.le_of_dvd (by decide : 0<2) t
    rcases le_total i j with h|h
    · left; rwa [min_eq_left h,←ei] at le
    right; rwa [min_eq_right h,←ej] at le
  have cost {N b : ℕ} (e : x+1=N*(P*b)) (sm : b≤2)
      (root : N∣z-1 ∨ N∣z+1) : x+1<2^3085 := by
    have bound := root_factor lt st lo gap (by decide : 2≤2) form e
      (root.imp_right fun u => ⟨rfl,u⟩)
    have side : x+1<2*s*(P*b)^2 := by
      calc
        _ = N*(P*b) := e
        _ < 2*s*(P*b)*(P*b) := Nat.mul_lt_mul_of_pos_right bound
          (Nat.pos_of_mul_pos_left (by omega : 0<N*(P*b)))
        _ = _ := by ring
    exact (triple_lower lt same div gap ⟨q^a,split⟩ paid side).trans_le
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm _)).trans (by decide))
  rcases small with sa|sb
  · exact cost (show x+1=B*(P*A) by rw [split,←ab];ring) sa (.inr bp)
  exact cost (show x+1=A*(P*B) by rw [split,←ab];ring) sb (.inl am)

theorem outside_single {X Y k : ℕ} (xp : 0<X) (yp : 0<Y) (mid : X∣Y)
    (avoid : ∀ q a P : ℕ, q.Prime → X=P*q^a → X*P^k∣Y → False) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣X ∧ q∣X ∧
      Y.factorization p<(k+1)*X.factorization p ∧
      Y.factorization q<(k+1)*X.factorization q := by
  have step (q : ℕ) (pr : q.Prime) :
      ∃ p : ℕ, p.Prime ∧ p≠q ∧ p∣X ∧ Y.factorization p<(k+1)*X.factorization p := by
    obtain ⟨P,hP⟩ := (pr.pow_dvd_iff_le_factorization xp.ne').mpr
      (le_refl (X.factorization q))
    have pp := Nat.pos_of_mul_pos_left (hP ▸ xp : 0<q^X.factorization q*P)
    by_contra! bad
    refine avoid q (X.factorization q) P pr (hP.trans (mul_comm _ _)) ?_
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero xp.ne' (pow_ne_zero _ pp.ne')) yp.ne').mp
    intro p
    rw [Nat.factorization_mul xp.ne' (pow_ne_zero _ pp.ne'),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have le := (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mpr mid p
    by_cases eq : p=q
    · subst p
      have v := congrArg (fun t : ℕ => t.factorization q) hP
      rw [Nat.factorization_mul (pow_ne_zero _ pr.ne_zero) pp.ne',Finsupp.add_apply,
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,pr.factorization_self,mul_one] at v
      rw [show P.factorization q=0 by omega,mul_zero,add_zero]
      exact le
    have le' := (Nat.factorization_le_iff_dvd pp.ne' xp.ne').mpr
      (dvd_trans (dvd_mul_left P _) (dvd_of_eq hP.symm)) p
    by_cases miss : X.factorization p=0
    · rw [show P.factorization p=0 by omega,mul_zero,add_zero]
      exact le
    have hp := (Nat.mem_primeFactors.mp (show p∈X.primeFactors by
      rwa [←Nat.support_factorization,Finsupp.mem_support_iff])).1
    have hit := bad p hp eq (Nat.dvd_of_factorization_pos miss)
    rw [add_mul,one_mul,add_comm] at hit
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left k le') _) hit
  obtain ⟨p,hp,_,dp,lp⟩ := step 2 Nat.prime_two
  obtain ⟨q,hq,ne,dq,lq⟩ := step p hp
  exact ⟨p,q,hp,hq,ne.symm,dp,dq,lp,lq⟩

end ConcentratedSupport

variable {x y z : ℕ}

/-- A single square endpoint quotient forces two distinct primes
below the tenfold valuation threshold at the centre. -/
theorem square_endpoint_below_ten (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^239≤x+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p<10*(x+1).factorization p ∧
      (y+1).factorization q<10*(x+1).factorization q := by
  apply outside_single (k:=9) (by omega) (by omega) (div 1 (by decide))
  intro q a P pr split paid
  have b := square_endpoint_cofactor lt same div
    (show x+1=P*(1*q^a) by simpa using split) paid form pr
  rw [one_pow,mul_one] at b
  exact large.not_gt b

/-- At a larger threshold, the same conclusion holds for a
threefold jump. The two primes need not be the same pair. -/
theorem square_endpoint_below_three (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^3085≤x+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣x+1 ∧ q∣x+1 ∧
      (y+1).factorization p<3*(x+1).factorization p ∧
      (y+1).factorization q<3*(x+1).factorization q := by
  apply outside_single (k:=2) (by omega) (by omega) (div 1 (by decide))
  intro q a P pr split paid
  exact large.not_gt (tripled_remainder lt same div split paid form pr)

#print axioms square_endpoint_below_ten
#print axioms square_endpoint_below_three
end ErdosWoods.Three
