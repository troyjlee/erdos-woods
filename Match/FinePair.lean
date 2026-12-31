import Match.Fourteen

/-! # A height comparison at index sixteen for fractional center caps -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset
namespace FinePair

def rates : Rates :=
  ⟨11, 14, 2736768898853, 2278820833224, 234859833982, 268623843146,
   6884394856405, 3723695592518, 11, 8, true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem valid : rates.Valid (Thousand.catalog .n16) := by decide +kernel

def shortRates : Rates :=
  ⟨1, 1, 321352989026, 255892791221, 27946877307, 30244431572,
    716958065652, 380689957287, 11, 8, true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem shortValid : shortRates.Valid (Thousand.catalog .n8) := by decide +kernel

/-- A local comparison at the center for the fractional cap 9 + 1/q. -/
def Fits (q a b r : ℕ) : Prop :=
  ∀ u v : ℕ, 1≤u → q*v≤(9*q+1)*u → r*v+a ≤ (a+r)*u+b*min (v-1) 8

theorem shortFits : Fits 1 255892791221 30244431572 26883939175 := by
  intro u v;omega

theorem unitalFits : Fits 1 2278820833224 268623843146 238776749463 := by
  intro u v;omega

theorem halfFits : Fits 2 2278820833224 268623843146 260459504611 := by
  intro u v hu hv
  by_cases large : 2≤u
  · omega
  have : v≤9*u := by omega
  omega

theorem thirdFits : Fits 3 2278820833224 268623843146 268265296464 := by
  intro u v hu hv
  by_cases large : 3≤u
  · omega
  have : v≤9*u := by omega
  omega

theorem quarterFits : Fits 4 2278820833224 268623843146 268623843146 := by
  intro u v hu hv
  by_cases large : 4≤u
  · omega
  have : v≤9*u := by omega
  omega

theorem center {X Y q a b r : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (fit : Fits q a b r)
    (cap : Y^q ∣ X^(9*q+1)) :
    r*log Y + a*log (rad X) ≤ (a+(r:ℝ))*log X+b*allRepeated 8 Y := by
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      r*((Y.factorization p:ℝ)*log p)+a*log p ≤
        (a+(r:ℝ))*((X.factorization p:ℝ)*log p)+
        b*((min (Y.factorization p-1) 8:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have le := (Nat.factorization_le_iff_dvd (pow_ne_zero q hy.ne')
      (pow_ne_zero _ hx.ne')).mpr cap p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,
      Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at le
    have z := fit _ _ (pr.factorization_pos_of_dvd hx.ne' dv) le
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul] at w
    linarith only [w]
  have total := sum_le_sum term
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total

end FinePair
end ErdosWoods.Three
