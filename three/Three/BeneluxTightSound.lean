import Three.BeneluxTightTraversal
import Three.BeneluxTightJoin

/-! Coverage of the residual-quotient traversal. -/

set_option autoImplicit false
set_option exponentiation.threshold 2048
namespace ErdosWoods.Three.Benelux.Tight.Traversal

private theorem mem_square {X Y A r D I K : ℕ} (f : Form X Y 2 A r D I)
    (a : A ≤ 52) (lo : 2^47 ≤ K) (hi : K < 2^300) (eq : K=A*r^2*I)
    (ai : A*I ≤ 16)
    (kr : K*(D*I^40)^4 < 2^340 ∨ (K*(D*I^40)^6 < 2^520 ∧ K < 2^180)) :
    (A*r,K) ∈ squares A := by
  have ri : D*I^40 < 2^81 := by simpa using f.residual
  have bound : D ≤ (2^81-1)/I^40 :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos f.pi)).mpr (by omega)
  have small : I ≤ 4 := by
    by_contra! gt
    have e := Nat.mul_le_mul_right (I^40) f.pd
    have t := Nat.pow_le_pow_left (show 5 ≤ I by omega) 40
    omega
  have ir : I ∈ [1,2,3,4] := by
    have pos := f.pi
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  apply List.mem_flatMap.mpr
  refine ⟨I,ir,?_⟩
  rw [ite_eq_left (Nat.ble_eq.mpr ai)]
  have h : square A I D = (A*r,K) := by
    simp only [square,f.split,Nat.mul_div_cancel _ f.pd,eq]
  refine List.mem_map.mpr ⟨D, List.mem_filter.mpr ⟨mem_divisors f.wide
    (by omega) f.div bound, ?_⟩, h⟩
  simp only [admitSquare,h,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
  omega

private theorem mem_cube {X Y C t E J L : ℕ} (f : Form X Y 3 C t E J)
    (c : C ≤ 146) (lo : 2^114 ≤ L) (hi : L < 2^695) (eq : L=C^2*t^3*J)
    (cj : C^2*J ≤ 58^2)
    (ls : L*(E^2*J^40)^6 < 2^766 ∨ (L*(E^2*J^40)^9 < 2^1174 ∧ L < 2^400)) :
    L ∈ cubes C := by
  have ri : E*J^20 < 2^61 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul,←pow_mul]
    exact f.residual
  have bound : E ≤ (2^61-1)/J^20 :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos f.pi)).mpr (by omega)
  have small : J ≤ 8 := by
    by_contra! gt
    have e := Nat.mul_le_mul_right (J^20) f.pd
    have t := Nat.pow_le_pow_left (show 9 ≤ J by omega) 20
    omega
  have jr : J ∈ [1,2,3,4,5,6,7,8] := by
    have pos := f.pi
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  apply List.mem_flatMap.mpr
  refine ⟨J,jr,?_⟩
  rw [ite_eq_left (Nat.ble_eq.mpr cj)]
  have h : cube C J E = L := by
    simp only [cube,f.split,Nat.mul_div_cancel _ f.pd,eq]
  refine List.mem_map.mpr ⟨E,List.mem_filter.mpr ⟨mem_divisors f.wide
    c f.div bound, ?_⟩, h⟩
  simp only [admitCube,h,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
  omega

private theorem fails {a r c d k l x : ℕ} (j : Joint a r c d k l x) :
    clear (a*r) k l = false := by
  have near : (l/k+7) % (a*r) ≤ 14 := by
    have h := j.low
    have e := Nat.sub_add_cancel j.high
    rw [←e, Nat.add_mod, Nat.mod_eq_zero_of_dvd j.hit, Nat.add_zero, Nat.mod_mod]
    exact (Nat.mod_le _ _).trans (by omega)
  have close := j.close
  unfold clear
  rw [Bool.or_eq_false_iff]
  rw [pow_two] at close
  simp only [Bool.eq_false_iff]
  constructor
  · intro h
    exact Nat.not_succ_le_self _ ((Nat.ble_eq.mp h).trans close)
  · intro h
    exact Nat.not_succ_le_self _ ((Nat.ble_eq.mp h).trans near)

theorem eliminate {X Y Z W A r D I C t E J d K L : ℕ} (u : Form X Y 2 A r D I)
    (v : Form Z W 3 C t E J) (j : Joint A r C d K L X)
    (k : K=A*r^2*I) (l : L=C^2*t^3*J) (ai : A*I ≤ 16)
    (kr : K*(D*I^40)^4 < 2^340 ∨ (K*(D*I^40)^6 < 2^520 ∧ K < 2^180))
    (cj : C^2*J ≤ 58^2)
    (ls : L*(E^2*J^40)^6 < 2^766 ∨ (L*(E^2*J^40)^9 < 2^1174 ∧ L < 2^400))
    (ok : check C = true) : False := by
  have ha := u.wide
  have hi : A ≤ 16 := (le_mul_of_one_le_right (Nat.zero_le A) u.pi).trans ai
  have h := List.all_eq_true.mp ok (A-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha] at h
  have valid : atGap A C d (squares A) (cubes C) = true := by
    simp only [pair,j.cop.gcd_eq_one,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    rcases j.D with rfl|rfl
    · exact h.1
    · exact h.2
  have row := List.all_eq_true.mp valid (A*r,K) (mem_square u j.square j.kl j.ku k ai kr)
  have yes : second C d K = true := by
    simpa only [second,Bool.or_eq_true,Nat.beq_eq] using j.second
  simp only [yes,Bool.not_true,Bool.false_or] at row
  have okL : first A d L = true := by simpa only [first,Nat.beq_eq] using j.first
  have result := List.all_eq_true.mp row L
    (List.mem_filter.mpr ⟨mem_cube v j.cube j.ll j.lu l cj ls,okL⟩)
  exact Bool.false_ne_true ((fails j).symm.trans result)

end ErdosWoods.Three.Benelux.Tight.Traversal
