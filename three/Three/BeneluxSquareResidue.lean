import Mathlib.Data.Int.ModEq
import Three.BeneluxSquareCosts
import Mathlib.Tactic.IntervalCases

/-!
# Clearing the denominators in the square and cube comparison

For distance two the four coordinates need denominators 2, 8, 8, 32.
In the cleared quadratic the mixed terms with the last coordinate
complete a square modulo 16. This excludes the integers from −6 to −1.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.SquareStep

theorem square_residue (k M Z E : ℤ) :
    (E+108*Z+756*M)^2 ≡ quad (16*k) (4*M) (4*Z) E 32 [ZMOD 16] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-19683*16*k^2 + 29808*4*k*M + 4644*4*k*Z - 2025*k*E - 266814*32*k
    - 7749*M^2 - 3402*M*Z + 83376*8*M + 44388*8*Z + 91125*64 - (27*Z+189*M)^2, ?_⟩
  unfold quad
  ring

private theorem gap {t P : ℤ} (res : t^2 ≡ P [ZMOD 16]) (lo : -7 < P) (hi : P < 1) :
    P = 0 := by
  have eq : t % 16 ≡ t [ZMOD 16] := by simp [Int.ModEq]
  have h := (eq.pow 2).trans res
  change (t%16)^2 % 16 = P % 16 at h
  have range : 0 ≤ t%16 ∧ t%16 ≤ 15 := by omega
  generalize t % 16 = a at h range
  obtain ⟨lower,upper⟩ := range
  interval_cases a <;> norm_num at h <;> omega

private theorem separated32 (d : ℤ) : 100 ≤ |correction d 32| := by
  unfold correction
  have split : (d+152064)^2 ≤ 154557^2 ∨ 154558^2 ≤ (d+152064)^2 := by
    by_cases upper : 154558 ≤ d+152064
    · right; nlinarith only [upper]
    by_cases lower : d+152064 ≤ -154558
    · right; nlinarith only [lower]
    have h := mul_nonneg (show 0 ≤ 154557-(d+152064) by omega)
      (show 0 ≤ 154557+(d+152064) by omega)
    left; nlinarith only [h]
  rcases split with lo|hi
  · exact le_trans (by nlinarith only [lo]) (neg_le_abs _)
  · exact le_trans (by nlinarith only [hi]) (le_abs_self _)

theorem forced32 {k M Z E : ℤ} {z s : ℚ} (hz : 0 < z) (tiny : z ≤ 1/2^46)
    (hs : |s| ≤ 1) (hk : s*(k/2:ℚ) = 1) (hm : s*V z s*(M/8:ℚ) = U z s)
    (hZ : (Z/8:ℚ) = z*(M/8:ℚ)) (hE : (E/32:ℚ) = s*z^2*(M/8:ℚ)^2) :
    1/1920 < z*(z^3/s)^2 := by
  by_contra! small
  obtain ⟨lo,hi,trail,f⟩ := shift_prices hz tiny hs small
  obtain ⟨p,r⟩ := expansions hk hm hZ hE
  let P := quad (16*k) (4*M) (4*Z) E 32
  let Q := correction (delta (16*k) (4*M) (4*Z) E 32) 32
  have pc : quad (k/2:ℚ) (M/8) (Z/8) (E/32) 1 = (P:ℚ)/1024 := by
    unfold P quad
    push_cast
    ring
  have qc : correction (delta (k/2:ℚ) (M/8) (Z/8) (E/32) 1) 1 = (Q:ℚ)/1024 := by
    unfold Q delta correction
    push_cast
    ring
  rw [pc] at p r
  rw [qc] at r
  rw [←p] at lo hi
  have zero : P = 0 := by
    apply gap (square_residue k M Z E)
    · by_contra! bad
      have le : (P:ℚ) ≤ -7 := by exact_mod_cast bad
      nlinarith only [lo, mul_le_mul_of_nonneg_right le (show 0 ≤ V z s^4 by positivity), f]
    · by_contra! bad
      have le : (1:ℚ) ≤ P := by exact_mod_cast bad
      nlinarith only [hi, mul_le_mul_of_nonneg_right le (show 0 ≤ V z s^4 by positivity), f]
  have qh : 100 ≤ |Q| := separated32 _
  have qf : (100:ℚ) ≤ |(Q:ℚ)| := by exact_mod_cast qh
  rw [zero,Int.cast_zero,zero_div,mul_zero,zero_add,sq,mul_assoc z z,mul_assoc] at r
  have key := mul_left_cancel₀ hz.ne' r
  rw [←key,abs_mul,abs_div,abs_of_nonneg (show 0 ≤ V z s^4 by positivity),
    abs_of_pos (by norm_num : (0:ℚ)<1024)] at trail
  nlinarith only [trail,mul_le_mul qf f (by norm_num) (abs_nonneg _)]

#print axioms forced32
end ErdosWoods.Three.Benelux.SquareStep
