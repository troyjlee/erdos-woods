import Three.BeneluxOrbitSign

/-!
# Jacobi symbols of odd-index terms

For z divisible by eight the signs in reciprocity and in reflection are
the signs of the indices themselves. Reduction modulo twice the smaller
index therefore implements the ordinary Jacobi algorithm.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta
open scoped NumberTheorySymbols

theorem U.at_parameter (z : ℤ) (m : ℕ) : U z m ≡ (m:ℤ) [ZMOD z] := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    have s := (Int.modEq_iff_dvd.mpr (U.residue z m)).symm
    rw [Nat.cast_succ]
    convert s.add ih using 1
    all_goals ring

private theorem twice (z : ℤ) (n : ℕ) :
    U z (2*n) ≡ 0 [ZMOD U z n] ∧ U z (2*n+1) ≡ 1 [ZMOD U z n] := by
  rw [(U.doubling _ _).1,(U.doubling _ _).2]
  refine ⟨Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _),?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨2*U z n-(z+2)*U z (n+1),?_⟩
  linear_combination -U.pell z n

private theorem period (z : ℤ) (n m : ℕ) :
    U z (2*n+m) ≡ U z m [ZMOD U z n] ∧
    U z (2*n+m+1) ≡ U z (m+1) [ZMOD U z n] := by
  induction m with
  | zero => simpa only [add_zero,zero_add,U.eq_1,U.eq_2] using twice z n
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    change U z (2*n+m+2) ≡ U z (m+2) [ZMOD U z n]
    rw [U.eq_3,U.eq_3]
    exact (ih.2.mul_left _).sub ih.1

private theorem mirror (z : ℤ) (n m a : ℕ) (e : a+m=2*n) :
    U z a ≡ -U z m [ZMOD U z n] ∧ U z (a+1) ≡ U z (m+1)-(z+2)*U z m [ZMOD U z n] := by
  induction m generalizing a with
  | zero =>
    rw [show a=2*n by omega]
    simpa only [zero_add,U.eq_1,U.eq_2,neg_zero,mul_zero,sub_zero] using twice z n
  | succ m ih =>
    obtain ⟨u,v⟩ := ih (a+1) (by omega)
    rw [show a+1+1=a+2 by omega,U.eq_3] at v
    constructor
    · convert (u.mul_left (z+2)).sub v using 1 <;> ring
    · rw [show m.succ+1=m+2 by omega,U.eq_3]
      convert u using 1; ring

theorem U.cast (z : ℤ) (p : 0<z) (m : ℕ) : ((U z m).toNat:ℤ) = U z m := by
  apply Int.toNat_of_nonneg
  suffices 0≤U z m ∧ U z m < U z (m+1) from this.1
  induction m with
  | zero => simp [U]
  | succ m ih =>
    change 0≤U z (m+1) ∧ U z (m+1)<U z (m+2)
    rw [U.eq_3 z m]
    exact ⟨by omega,by linarith only [ih.2,mul_pos p (show 0<U z (m+1) by omega)]⟩

theorem U.jacobi_odd (z : ℤ) (p : 0<z) (e : 8∣z) (m n : ℕ)
    (om : m%2=1) (on' : n%2=1) :
    J(U z m | (U z n).toNat) = J((m:ℤ) | n) := by
  have mod8 (a : ℕ) : (U z a).toNat%8 = a%8 := by
    have u := ((U.at_parameter z a).of_dvd e)
    rw [←U.cast z p a] at u
    exact Int.natCast_modEq_iff.mp u
  have om' := mod8 m
  have on := mod8 n
  have em : (U z m).toNat%2=1 := by omega
  have en : (U z n).toNat%2=1 := by omega
  rcases lt_trichotomy m n with h|rfl|h
  · have rev := U.jacobi_odd z p e n m on' om
    have u := jacobiSym.quadratic_reciprocity_if em en
    rw [U.cast z p m,U.cast z p n,rev] at u
    rw [←u,←jacobiSym.quadratic_reciprocity_if om on']
    split_ifs <;> first | rfl | omega
  · by_cases h : m=1
    · simp [h,U]
    have g := U.growth (z:=z) (by omega) (m-1)
    rw [show m-1+1=m by omega] at g
    have l := U.cast z p m
    have high : 1<(U z m).toNat := by
      have d := U.growth (z:=z) (by omega) (m-2)
      rw [show m-2+1=m-1 by omega] at d
      omega
    have u : U z m ≡ 0 [ZMOD (↑(U z m).toNat:ℤ)] := by rw [l]; simp [Int.ModEq]
    rw [jacobiSym.mod_left' u, jacobiSym.zero_left high,
      jacobiSym.mod_left' (show (m:ℤ) ≡ 0 [ZMOD (m:ℤ)] by simp [Int.ModEq]),
      jacobiSym.zero_left (by omega)]
  by_cases b : 2*n≤m
  · have u := (period z n (m-2*n)).1
    rw [Nat.add_sub_of_le b] at u
    have v : (m:ℤ) ≡ ↑(m-2*n:ℕ) [ZMOD (n:ℤ)] := by
      rw [Int.modEq_iff_dvd];refine ⟨-2,?_⟩;omega
    rw [←U.cast z p n] at u
    rw [jacobiSym.mod_left' u,jacobiSym.mod_left' v]
    exact U.jacobi_odd z p e _ _ (by omega) on'
  have u := (mirror z n (2*n-m) m (by omega)).1
  have v : (m:ℤ) ≡ -↑(2*n-m:ℕ) [ZMOD (n:ℤ)] := by
    rw [Int.modEq_iff_dvd];refine ⟨-2,?_⟩;omega
  rw [←U.cast z p n] at u
  rw [jacobiSym.mod_left' u,jacobiSym.mod_left' v,jacobiSym.neg _ (Nat.odd_iff.mpr en),
    jacobiSym.neg _ (Nat.odd_iff.mpr on'),U.jacobi_odd z p e _ _ (by omega) on',
    ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> first | rfl | omega
termination_by (m+n,n)
decreasing_by all_goals omega

#print axioms U.jacobi_odd
end ErdosWoods.Three.Benelux.Vieta
