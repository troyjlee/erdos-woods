import Three.BeneluxNextCaps
import Three.BeneluxNextBoxes

/-!
# Coverage of the reverse-42 scan

The proof uses the cap on each divisor before forming its quotient.
A genuine pair of quotients must pass both congruence tests and
cannot be discarded by the final remainder check.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Next
open Traversal

private theorem square_row {A D I K : ℕ}
    (a : 2 ≤ A) (ai : A*I ≤ 34) (pi : 0 < I) (ip : I ≤ 4)
    (div : D ∣ A^40) (bound : D*I^41 < 2^84)
    (k : K = A*(A^41/D)^2*I) (lo : 2^47 ≤ K) (hi : K < 2^414)
    (save : K*(D*I^41)^5 < 2^434 ∨ (K*(D*I^41)^10 < 2^886 ∧ K < 2^186)) :
    (A*(A^41/D),K) ∈ squares A := by
  have ir : I ∈ [1,2,3,4] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have aa : A ≤ 34 := (Nat.le_mul_of_pos_right _ pi).trans ai
  have sp : A^41 = A^41/D*D := (Nat.div_mul_cancel
    (div.trans (pow_dvd_pow _ (by decide : 40 ≤ 41)))).symm
  have cap := cap_square a pi sp k bound save
  refine List.mem_flatMap.mpr ⟨I,ir,?_⟩
  rw [ite_eq_left (Nat.ble_eq.mpr ai)]
  have h : square A I D = (A*(A^41/D),K) := by rw [k];rfl
  refine List.mem_map.mpr ⟨D,List.mem_filter.mpr
    ⟨Tight.mem_divisors40 a (by omega) div cap,?_⟩,h⟩
  simp only [admitSquare,h,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
  omega

private theorem cube_row {C E J L : ℕ}
    (c : 2 ≤ C) (cc : C ≤ 211) (cj : C^2*J ≤ 211^2) (pj : 0 < J) (jp : J ≤ 8)
    (div : E ∣ C^40) (bound : E*J^20 < 2^64)
    (l : L = C^2*(C^41/E)^3*J) (lo : 2^114 ≤ L) (hi : L < 2^946)
    (save : L*(E^2*J^41)^8 < 2^1045 ∨ (L*(E^2*J^41)^16 < 2^2135 ∧ L < 2^404)) :
    L ∈ cubes C := by
  have jr : J ∈ [1,2,3,4,5,6,7,8] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have sp : C^41 = C^41/E*E := (Nat.div_mul_cancel
    (div.trans (pow_dvd_pow _ (by decide : 40 ≤ 41)))).symm
  have cap := cap_cube c pj sp l bound save
  refine List.mem_flatMap.mpr ⟨J,jr,?_⟩
  rw [ite_eq_left (Nat.ble_eq.mpr cj)]
  have h : cube C J E = L := l.symm
  refine List.mem_map.mpr ⟨E,List.mem_filter.mpr
    ⟨Tight.mem_divisors40 c cc div cap,?_⟩,h⟩
  simp only [admitCube,h,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
  omega

theorem exhaust {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (ok : ∀ {c : ℕ}, 2 ≤ c → c ≤ 211 → check c = true) :
    ¬ (x+i ∣ (y+i)^42 ∧ x+j ∣ (y+j)^42 ∧ x+k ∣ (y+k)^42) := by
  intro back
  obtain ⟨A,C,D,E,I,J,d,K,L,a,ai,c,cj,pi,ip,pj,jp,divD,divE,bD,bE,k,l,_,_,
    kl,ku,ll,lu,ks,ls,dd,cop,one,two,close,rem⟩ :=
    boxes hx lt same hi hj hk ij jk ik sq cube seven back
  have aa := (Nat.le_mul_of_pos_right _ pi).trans ai
  have cc : C ≤ 211 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_mul_of_pos_right _ pj).trans cj)
  have h := List.all_eq_true.mp (ok c cc) (A-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel a] at h
  have valid : atGap A C d (squares A) (cubes C) = true := by
    simp only [pair,cop.gcd_eq_one,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    rcases dd with rfl|rfl
    · exact h.1
    · exact h.2
  have row := List.all_eq_true.mp valid (A*(A^41/D),K)
    (square_row a ai pi ip divD bD k kl ku ks)
  have yes : second C d K = true := by
    simpa only [second,Bool.or_eq_true,Nat.beq_eq] using two
  simp only [yes,Bool.not_true,Bool.false_or] at row
  have pass : first A d L = true := by simpa only [first,Nat.beq_eq] using one
  have result := List.all_eq_true.mp row L
    (List.mem_filter.mpr ⟨cube_row c cc cj pj jp divE bE l ll lu ls,pass⟩)
  simp only [Traversal.clear,Bool.or_eq_true,Nat.ble_eq] at result
  rw [pow_two] at close
  omega

#print axioms exhaust
end ErdosWoods.Three.Benelux.Next
