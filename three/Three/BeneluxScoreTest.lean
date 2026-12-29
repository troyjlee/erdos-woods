import Three.BeneluxScore
import Three.BeneluxExactGap

/-!
# The earlier refined size bound implies both score comparisons

Each side of the refined test is transferred separately. The comparison
for a column divisible by four uses 24² ≤ 2·17², and for the other even
column uses 2·12² ≤ 17².
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Shared
open Reduced

private theorem scale (x y : ℕ) :
    weight (y+2) * (coefficient y * overlap x y ^ 2)^2 ≤ 17^2 * weight y ∧
    weight y * (coefficient (y+2) * overlap x y ^ 2)^2 ≤ 17^2 * weight (y+2) := by
  have hy : overlap x y ∣ y := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have d : overlap x y ∣ 2 := by
    have h : overlap x y ∣ y+2 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    simpa using Nat.dvd_sub h hy
  unfold weight coefficient
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ d with e|e
  · rw [e]
    split_ifs <;> norm_num <;> omega
  rw [e] at hy ⊢
  split_ifs <;> norm_num <;> omega

private theorem square {U V H B w w' : ℕ}
    (cost : w' * (B * H ^ 2)^2 ≤ 17^2 * w) (test : 17*V^2 ≤ B*U^2*H^2) :
    w' * V^4 ≤ w * U^4 := by
  apply Nat.le_of_mul_le_mul_left (c:=17^2) _ (by decide)
  calc
    _ = w' * (17*V^2)^2 := by ring
    _ ≤ w' * (B*U^2*H^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left test _)
    _ = w' * (B*H^2)^2 * U^4 := by ring
    _ ≤ 17^2*w*U^4 := Nat.mul_le_mul_right _ cost
    _ = _ := by ring

theorem upper_score {x y A : ℕ} (hx : 0 < x) (lt : x < y)
    (allow : A ≤ exactGap (x+1) (y+1)^2)
    (test : 17*gap x y ^2 ≤ coefficient y * (x.gcd y)^2*A) :
    score (x+2) (y+2) ≤ score x y := by
  rw [←commonGap_exact lt] at allow
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  exact square (scale x y).1 (transfer_gap_bound cp (overlaps hx).1 allow test)

theorem lower_score {x y A : ℕ} (hx : 0 < x) (lt : x < y)
    (allow : A ≤ exactGap (x+1) (y+1)^2)
    (test : 17*gap (x+1) (y+1) ^2 ≤ coefficient (y+2) * ((x+2).gcd (y+2))^2*A) :
    score x y ≤ score (x+2) (y+2) := by
  rw [←commonGap_exact lt] at allow
  have cp : 0 < commonGap x y := Nat.gcd_pos_of_pos_left _ (gap_pos lt)
  exact square (scale x y).2 (transfer_gap_bound cp (overlaps hx).2 allow test)

private theorem classical_scores {a b : ℕ} (ha : 1 < a) (eq : b+1 = (a+1)^2) :
    score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1) := by
  have e : b = a*(a+2) := by nlinarith only [eq]
  have d : (a+2).gcd (b+2) ∣ 2 := by
    have db : (a+2).gcd (b+2) ∣ b := (Nat.gcd_dvd_left _ _).trans ⟨a,by rw [e,mul_comm]⟩
    simpa using Nat.dvd_sub (Nat.gcd_dvd_right (a+2) (b+2)) db
  have h : a+1 ∣ b+1 := ⟨a+1,by rw [eq,sq]⟩
  constructor
  · by_cases two : a = 2
    · rw [e,two]
      decide
    unfold score
    rw [Nat.gcd_eq_left (show a ∣ b from ⟨a+2,e⟩)]
    have f := Nat.pow_le_pow_left (Nat.le_of_dvd (by decide : 0 < 2) d) 4
    have g := Nat.pow_le_pow_left (show 3 ≤ a by omega) 4
    unfold weight
    split_ifs <;> omega
  unfold score
  rw [Nat.gcd_eq_left h]
  have bp : 0 < b := by nlinarith only [ha,eq]
  have w : weight (b-1) ≤ weight (b+1) := by
    by_cases even : 2 ∣ a+1
    · have : 4 ∣ b+1 := by rw [eq]; exact pow_dvd_pow_of_dvd even 2
      unfold weight
      split_ifs <;> omega
    have : ¬ 2 ∣ b+1 := by rw [eq]; exact fun h => even (Nat.prime_two.dvd_of_dvd_pow h)
    unfold weight
    split_ifs <;> omega
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left
    ((Nat.gcd_le_left _ (show 0 < a-1 by omega)).trans (by omega)) _)

theorem score_of_refined {a b : ℕ} (ha : 1 < a) (lt : a < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (test : 17 * gap a b ^ 2 ≤
      min (coefficient b * (a.gcd b)^2 * refined (a+1) (b+1))
        (coefficient (b+1) * ((a+1).gcd (b+1))^2 * refined a b)) :
    score (a+2) (b+2) ≤ score a b ∧ score (a-1) (b-1) ≤ score (a+1) (b+1) := by
  by_cases sq : b+1=(a+1)^2
  · exact classical_scores ha sq
  have ind (i : ℕ) (hi : i < 2) (m n : ℕ) (nz : m ≠ 0 ∨ n ≠ 0) :
      (a+i)^m ≠ (b+i)^n :=
    fun e => sq (dependent_classification (by omega : 0 < a) lt left.symm.subset
      right.symm.subset hi nz e).1
  obtain ⟨l,r⟩ := le_min_iff.mp test
  constructor
  · exact upper_score (by omega) lt
      (refined_le_exact (by omega) (Nat.succ_lt_succ lt) (ind 1 (by decide))) l
  cases a with
  | zero => omega
  | succ x =>
    cases b with
    | zero => omega
    | succ y =>
      exact lower_score (by omega : 0 < x) (by omega : x < y)
        (refined_le_exact ha lt (ind 0 (by decide))) r

#print axioms score_of_refined
end ErdosWoods.Three.Benelux.Shared
