import Match.Fourteen
import Three.BeneluxQuarticDefect

/-! # A uniform prime valuation ratio strictly above 127/14 at the center -/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three
open Benelux Benelux.Shared
variable {x y : ℕ}

private theorem gap_ten {s : ℕ} (hx : 2≤x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) : s^3<2^163 ∧ s^3<2^98*(x+1) := by
  have h : s*(x+1)^3 ≤ 3*(y+1) := by
    have b : 2*(x+1)^2 ≤ 3*x*(x+2) := by nlinarith
    have h' := Nat.mul_le_mul_right ((x+1)*s) b
    linarith only [h', gap, Nat.sub_le y x]
  have u : s^3 < 2^98*(x+1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((x+1)^9))
    calc
      _ = (s*(x+1)^3)^3 := by ring
      _ ≤ (3*(y+1))^3 := Nat.pow_le_pow_left h _
      _ = 3^3*(y+1)^3 := by ring
      _ < 2^5*(2^93*(x+1)^10) := Nat.mul_lt_mul_of_lt_of_le (by decide)
        (match_power_ten same cap).le (by positivity)
      _ = _ := by ring
  refine ⟨u.trans_le ?_,u⟩
  rw [show 163=98+65 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (match_center_ten_small lt same div cap).le

theorem match_center_fraction (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) : ¬(y+1)^14 ∣ (x+1)^127 := by
  intro c
  have cap : y+1∣(x+1)^10 := by
    by_contra bad
    obtain ⟨p,_,_,gt⟩ := high_factor (by omega) (by omega) (same 1 (by decide)) bad
    have a := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr c p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at a
    omega
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have start := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨ub,lim⟩ := gap_ten (by omega) lt same div cap gap
  obtain ⟨V,v⟩ := m
  have form : 2*V+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  rw [v,pow_succ' (x+1) 9] at cap
  obtain ⟨B,b⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega) cap
  have fresh : ¬V∣(x+1)^8 := by
    intro h
    apply match_no_center_nine lt same div
    rw [v,pow_succ' (x+1) 8]
    exact Nat.mul_dvd_mul (dvd_refl _) h
  rw [v,mul_pow,show 127=14+113 by decide,pow_add] at c
  exact Dividing.Tenth.quartic_defect (by omega) lo form b.symm fresh
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) c) ub lim

theorem match_center_ratio (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ 127*(x+1).factorization p < 14*(y+1).factorization p := by
  by_contra! all
  apply match_center_fraction lt same div
  rw [←Nat.factorization_le_iff_dvd (by positivity) (by positivity),
    Nat.factorization_pow,Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p∈(y+1).primeFactors
  · exact all p (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset h))
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at h
  rw [h,mul_zero]
  exact Nat.zero_le _

#print axioms match_center_fraction
#print axioms match_center_ratio
end ErdosWoods.Three
