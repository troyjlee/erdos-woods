import Match.RadicalCost

/-!
# The shifted multiplier pays for four pairs of valuation layers

For a prime of X with u copies in X and w additional copies in Y,
at least min(w,2u) copies occur in s−2. Below the tenfold threshold
we have w ≤ 9u−1. At and above it we pay one extra copy per prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three.RadicalExcess
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders
open Real Finset
open private log_budget from Match.HighCost

theorem shifted {X Y V s : ℕ} (xp : 0<X) (yp : 0<Y) (lo : 2<s)
    (same : X.primeFactors=Y.primeFactors) (mul : Y=X*V)
    (gap : 2*V+(s-2)=s*X^2) :
    log Y + log (rad X) ≤ log (tenExcess X Y) + log (highPart X Y) +
      2*log X + 4*log (s-2:ℕ) := by
  have vp : 0<V := Nat.pos_of_mul_pos_left (mul ▸ yp : 0<X*V)
  have dp : 0<s-2 := by omega
  have g : V.gcd (X^2) ∣ s-2 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) 2)).mp
    rw [gap]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      (Y.factorization p:ℝ)*log p + log p ≤
        ((tenExcess X Y).factorization p:ℝ)*log p +
        ((highPart X Y).factorization p:ℝ)*log p +
        2*((X.factorization p:ℝ)*log p) + 4*(((s-2).factorization p:ℝ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have hu := pr.factorization_pos_of_dvd xp.ne' dv
    have le := (Nat.factorization_le_iff_dvd
      (Nat.gcd_pos_of_pos_left _ vp).ne' dp.ne').mpr g p
    rw [Nat.factorization_gcd vp.ne' (by positivity),Finsupp.inf_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
    have yw : Y.factorization p=X.factorization p+V.factorization p := by
      rw [mul,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply]
    have z : Y.factorization p+1 ≤ (tenExcess X Y).factorization p +
        (highPart X Y).factorization p + 2*X.factorization p+4*(s-2).factorization p := by
      rw [tenExcess_factorization xp yp,highPart_factorization]
      split <;> omega
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at w
    linarith only [w]
  have total := sum_le_sum term
  simp only [sum_add_distrib,←mul_sum,←log_sum yp] at total
  rw [log_rad_sum,log_sum xp,same]
  exact total.trans (add_le_add (add_le_add (add_le_add
    (log_budget (tenExcess_pos yp) Y) (log_budget (highPart_pos X Y) Y)) le_rfl)
    (mul_le_mul_of_nonneg_left (log_budget dp Y) (by norm_num)))

#print axioms shifted
end ErdosWoods.Three.RadicalExcess
