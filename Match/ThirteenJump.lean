import Match.ThirteenExcess

/-! # A quantitative thirteenth-power exclusion and its concentration consequence -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 2600
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders
variable {x y B : ℕ}

theorem match_thirteen_excess (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (bp : 0<B) (cap : y+1∣B*(x+1)^13) :
    (x+1)^8<2^2280*B^25 := by
  let X := x+1
  let E := tenExcess X (y+1)
  have xp : 0<X := by unfold X;omega
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  rcases lt_or_ge (x+1) (2^25) with small|high
  · calc
      _ < ((2:ℕ)^25)^8 := Nat.pow_lt_pow_left small (by decide)
      _ ≤ 2^2280 := by decide +kernel
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos bp)
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨V,v⟩ := div 1 (by decide)
  have sp : 0<s := by omega
  have form := Excess.form lt v (by omega) gap
  have d : V∣B*X^12 := by
    apply Nat.dvd_of_mul_dvd_mul_left xp
    rw [←v,mul_left_comm,←pow_succ' X 12]
    exact cap
  have m := ThirteenExcess.trade xp yp bp cap v form
  have h := NineExcess.cost lt same div gap high
  rw [←Nat.cast_succ] at h
  change 8104021345108*log s ≤ 2707421172194*log X +
    820410560028*log E + 160760000000000 at h
  have g := log_le_log (by positivity : (0:ℝ)<(E:ℝ)^4)
    (show (E:ℝ)^4≤s*(X:ℝ)^2*(B:ℝ)^3 by exact_mod_cast m)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at g
  have b := log_nonneg (show (1:ℝ)≤B by exact_mod_cast bp)
  have goal : (X:ℝ)^8<2^2280*(B:ℝ)^25 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    rcases ThirteenExcess.arithmetic (by unfold X;omega : 2≤X) bp lo form d with a|a
    · have c := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^2)
        (show (X:ℝ)^2≤2^37*(B:ℝ)^6 by exact_mod_cast a)
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at c
      norm_num only [Nat.cast_ofNat] at c ⊢
      linarith only [b,c,log_two_gt_d9]
    have c := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^2)
      (show (X:ℝ)^2≤2*3*B*(s:ℝ)^4 by exact_mod_cast a)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow] at c
    norm_num only [Nat.cast_ofNat] at c g ⊢
    linarith only [b,c,g,h,log_two_gt_d9,log_three_lt_d9]
  exact_mod_cast goal

theorem match_thirteen_jump (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^285≤x+1) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 13*(x+1).factorization p < (y+1).factorization p := by
  by_contra! none
  have c : y+1∣1*(x+1)^13 := by
    rw [one_mul]
    apply (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mp
    intro p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases a : p∈(y+1).primeFactors
    · exact none p (Nat.prime_of_mem_primeFactors a)
        (Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset a))
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at a
    omega
  have z := match_thirteen_excess lt same div (by decide : 0<1) c
  rw [one_pow,mul_one] at z
  have u := Nat.pow_le_pow_left high 8
  rw [←pow_mul] at u
  exact z.not_ge u

theorem match_concentrated_thirteen {p : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hp : p.Prime) :
    let E := tenExcess (x+1) (y+1)
    let F := E/p^(E.factorization p)
    2^2280*F^25≤(x+1)^8 → 13*(x+1).factorization p < (y+1).factorization p := by
  intro E F big
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  have ep : 0<E := tenExcess_pos yp
  have split : E=F*p^(E.factorization p) :=
    (Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization ep.ne').mpr le_rfl)).symm
  have fp := Nat.pos_of_mul_pos_right (split ▸ ep : 0<F*p^(E.factorization p))
  by_contra! low
  have d : p^(E.factorization p)∣(x+1)^3 := by
    apply (hp.pow_dvd_iff_le_factorization (by positivity)).mpr
    unfold E
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,tenExcess_factorization xp yp]
    omega
  apply (match_thirteen_excess lt same div fp ?_).not_ge big
  apply (tenExcess_cap (x+1) (y+1)).trans
  change E*(x+1)^10∣F*(x+1)^13
  rw [split,show 13=3+10 by decide,pow_add (x+1),←mul_assoc]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) d) (dvd_refl _)

#print axioms match_thirteen_excess
#print axioms match_thirteen_jump
#print axioms match_concentrated_thirteen
end ErdosWoods.Three
