import Match.ConcentratedSupportBound

/-!
# A centre quotient with no prime of exponent one

If a prime is promoted directly from exponent one in the smaller
centre to at least three in the larger, its square divides s−2.
That halves the logarithmic allowance for these upgrades.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 400
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y s p k V : ℕ}

namespace ConcentratedSupport

private theorem extract {n : ℕ} (hn : 0<n) :
    ∃ G : ℕ, 0<G ∧ G^2≤n ∧ ∀ r : ℕ, r.Prime → r^2∣n → r∣G := by
  let A := n.primeFactors.filter (fun p => 2≤n.factorization p)
  refine ⟨∏ p∈A,p, prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
    Nat.le_of_dvd hn ?_, ?_⟩
  · rw [←prod_pow]
    have e := prod_dvd_prod_of_dvd (s:=A) (fun p => p^2) (fun p => p^n.factorization p)
      fun p hp => pow_dvd_pow p (mem_filter.mp hp).2
    exact e.trans ((prod_dvd_prod_of_subset A n.primeFactors _ (filter_subset _ _)).trans
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn.ne').symm))
  intro r pr dr
  exact dvd_prod_of_mem id (mem_filter.mpr ⟨pr.mem_primeFactors
    ((dvd_pow_self r (by decide : 2≠0)).trans dr) hn.ne',
    (pr.pow_dvd_iff_le_factorization hn.ne').mp dr⟩)

theorem skipped_cost (lt : x<y) (lo : 2<s)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors) (dv : x+1∣y+1)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (skip : ∀ r : ℕ, r.Prime → (x+1).factorization r=1 → (y+1).factorization r≠2) :
    ∃ G : ℕ, 0<G ∧ G^2≤s ∧
      2*log (rad (x+1)) ≤ log ((x:ℝ)+1)+log (singlePart (y+1))+log G := by
  obtain ⟨V,form⟩ := dv
  have vp : 0<V := Nat.pos_of_mul_pos_left (by omega : 0<(x+1)*V)
  have eq : 2*V+(s-2) = s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<x+1)
    have t : s-2+2=s := by omega
    linarith only [form,gap,Nat.sub_add_cancel lt.le,congrArg (fun a => a*(x+1)) t]
  obtain ⟨G,gp,gs,reach⟩ := extract (by omega : 0<s-2)
  have paid (r : ℕ) (pr : r.Prime) (one : (x+1).factorization r=1)
      (two : 2≤(y+1).factorization r) : r∣G := by
    have high : 3≤(y+1).factorization r := by have := skip r pr one;omega
    rw [form,Nat.factorization_mul (by omega) vp.ne',Finsupp.add_apply,one] at high
    have hit := (pr.pow_dvd_iff_le_factorization vp.ne').mpr (by omega : 2≤V.factorization r)
    have dx := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
    apply reach r pr
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hit 2)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx _) _
  refine ⟨G,gp,by omega,?_⟩
  simpa only [Nat.cast_succ] using log_budget_simple (by omega) (by omega) gp (same 1 (by decide)) paid

end ConcentratedSupport
open ConcentratedSupport

theorem singlePart_skipped (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (skip : ∀ r : ℕ, r.Prime → (x+1).factorization r=1 → (y+1).factorization r≠2) :
    x+1 < 2^324*(singlePart (y+1))^10 := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_dvd_iff] at l
    omega)
  have st := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l (div 1 (by decide)) (div 2 (by decide))
  have pos := singlePart_pos (y+1)
  by_cases c : 2^25 ≤ x+1
  · obtain ⟨G,gp,gs,cost⟩ := skipped_cost lt (by omega) same (div 1 (by decide)) gap skip
    obtain ⟨hi,wide⟩ := large_of_centre lt same div gap c
    have h := large_bound lt same div gap hi wide gp cost
    have small := log_le_log (by positivity : (0:ℝ)<(G:ℝ)^2)
      (show (G:ℝ)^2≤s by exact_mod_cast gs)
    rw [log_pow] at small
    norm_num only [Nat.cast_ofNat] at small
    have sp := log_nonneg (show (1:ℝ) ≤ singlePart (y+1) by exact_mod_cast pos)
    have result : (x:ℝ)+1 < 2^324*(singlePart (y+1):ℝ)^10 := by
      apply (log_lt_log_iff (by positivity) (by positivity)).mp
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_floor lo,h,sp,small,log_two_gt_d9]
    exact_mod_cast result
  exact lt_of_lt_of_le (lt_of_not_ge c) (le_trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by decide : 25≤324))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)))

theorem singlePart_prime_quotient (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime)
    (form : y+1=(x+1)*p^k) :
    x+1 < 2^324*(singlePart (y+1))^10 := by
  apply singlePart_skipped lt same div
  intro r pr one two
  rw [form,Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,one] at two
  have e : k*(p.factorization r)=1 := by omega
  have k1 : k=1 := Nat.eq_one_of_dvd_one ⟨_,e.symm⟩
  rw [k1,pow_one] at form
  have px : p ∣ x+1 := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset
    (hp.mem_primeFactors (form ▸ dvd_mul_left _ _) (by omega)))
  have pbound := Nat.le_of_dvd (by omega : 0<x+1) px
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_dvd_iff] at l
    omega)
  have st := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l (div 1 (by decide)) (div 2 (by decide))
  have g : x*(x+1)*(x+2)≤2*(y-x) := by
    rw [gap]
    exact Nat.le_mul_of_pos_right _ (by omega)
  nlinarith only [g,st,form,Nat.sub_add_cancel lt.le,Nat.mul_le_mul_left (x+1) pbound,
    Nat.mul_le_mul_right (x+1) (show 2*(x+1)≤x*(x+2) by nlinarith)]

theorem singlePart_witness {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (same : X.primeFactors=Y.primeFactors)
    (dv : X∣Y) (ne : singlePart Y ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ X.factorization r=1 ∧ Y.factorization r=1 := by
  obtain ⟨r,pr,hit⟩ := Nat.exists_prime_and_dvd ne
  exact ⟨r,pr,singlePart_matches hx hy same dv pr hit⟩

theorem simple_neutral_prime (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^355 ≤ x+1) :
    ∃ r : ℕ, r.Prime ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 := by
  apply singlePart_witness (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide))
  intro one
  have cut := singlePart_lower lt same div
  rw [one,one_pow,mul_one] at cut
  exact high.not_gt cut

theorem simple_neutral_outside (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime)
    (form : y+1=(x+1)*p^k) (high : 2^324≤x+1) :
    ∃ r : ℕ, r.Prime ∧ r≠p ∧ (x+1).factorization r=1 ∧ (y+1).factorization r=1 := by
  have cut := singlePart_prime_quotient lt same div hp form
  have ne : singlePart (y+1) ≠ 1 := by
    intro one
    rw [one,one_pow,mul_one] at cut
    exact high.not_gt cut
  obtain ⟨r,pr,one,other⟩ := singlePart_witness (by omega) (by omega)
    (same 1 (by decide)) (div 1 (by decide)) ne
  refine ⟨r,pr,?_,one,other⟩
  intro e
  subst r
  rw [form,Nat.factorization_mul (by omega) (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self,mul_one,one] at other
  rw [show k=0 by omega,pow_zero,mul_one] at form
  omega

/-- When the larger centre is obtained by multiplying by a prime
power, a cofactor that is itself a proper power is impossible above
the threshold. Here q need not be prime. -/
theorem prime_quotient_power_cofactor {a b q : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime)
    (form : y+1=(x+1)*p^k) (cofactor : x+1=p^a*q^b) (proper : 2≤b) :
    x+1 < 2^324 := by
  by_contra! high
  obtain ⟨r,pr,rp,one,_⟩ := simple_neutral_outside lt same div hp form high
  have dx := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
  rw [cofactor] at dx
  have rq : r∣q := by
    rcases pr.dvd_mul.mp dx with da|db
    · exact False.elim (rp ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow da)))
    exact pr.dvd_of_dvd_pow db
  have high2 : r^2 ∣ x+1 := by
    rw [cofactor]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd rq 2).trans (pow_dvd_pow _ proper)) _
  have := (pr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp high2
  omega

#print axioms simple_neutral_prime
#print axioms simple_neutral_outside
#print axioms prime_quotient_power_cofactor
#print axioms singlePart_skipped
#print axioms singlePart_prime_quotient
end ErdosWoods.Three
