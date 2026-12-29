import Three.BeneluxScanDivisors
import Three.BeneluxScanCaps

/-!
# Coverage of the square and cube rows for reverse exponent 43

The hypotheses are the corresponding individual conditions of
`Search43.boxes`. The square row also records the modulus used in
the final comparison with the quotient of the two entries.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace ErdosWoods.Three.Benelux.Search43

theorem mem_square {A D I K : ℕ} (a : 2 ≤ A) (aa : A ≤ 232)
    (pi : 0 < I) (div : D ∣ A^41) (k : K = A*(A^42/D)^2*I)
    (lo : 2^47 ≤ K) (hi : K < 2^654)
    (save : K*(D*I^42)^8 < 2^710 ∨ (K < 2^193 ∧ D*I^42 < 2^91)) :
    (A*(A^42/D),K) ∈ squares A := by
  have pd := Nat.pos_of_dvd_of_pos div (Nat.pow_pos (by omega : 0 < A))
  have sp : A^42 = A^42/D*D := (Nat.div_mul_cancel
    (div.trans (pow_dvd_pow _ (by decide : 41 ≤ 42)))).symm
  obtain ⟨ip,bound⟩ := cap_square a pi pd sp k lo save
  have ir : I ∈ [1,2,3,4] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have h : square A I D = (A*(A^42/D),K) := by rw [k];rfl
  have pass : admitSquare A I D = true := by
    simp only [admitSquare,h,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
    omega
  refine List.mem_flatMap.mpr ⟨I,ir,?_⟩
  rw [Trial.emits_eq]
  exact List.mem_filterMap.mpr ⟨D,Trial.mem_divisors a (by omega) div bound,by simp [pass,h]⟩

theorem mem_cube {C E J L : ℕ} (c : 2 ≤ C) (cc : C ≤ 3530)
    (pj : 0 < J) (div : E ∣ C^41) (l : L = C^2*(C^42/E)^3*J)
    (lo : 2^114 ≤ L) (hi : L < 2^1495)
    (save : L*(E^2*J^42)^12 < 2^1603 ∨ (L < 2^414 ∧ E^2*J^42 < 2^137)) :
    L ∈ cubes C := by
  have pe := Nat.pos_of_dvd_of_pos div (Nat.pow_pos (by omega : 0 < C))
  have sp : C^42 = C^42/E*E := (Nat.div_mul_cancel
    (div.trans (pow_dvd_pow _ (by decide : 41 ≤ 42)))).symm
  obtain ⟨jp,bound⟩ := cap_cube c pj pe sp l lo save
  have jr : J ∈ [1,2,3,4,5,6,7,8,9] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have h : cube C J E = L := l.symm
  have pass : admitCube C J E = true := by
    simp only [admitCube,h,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
    omega
  refine List.mem_flatMap.mpr ⟨J,jr,?_⟩
  rw [Trial.emits_eq]
  exact List.mem_filterMap.mpr ⟨E,Trial.mem_divisors c cc div bound,by simp [pass,h]⟩

#print axioms mem_square
#print axioms mem_cube
end ErdosWoods.Three.Benelux.Search43
