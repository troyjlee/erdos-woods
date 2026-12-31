import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic tests for a concentrated center

A divisor of V sees sX² = s−2. Eliminating X² from a second quadratic
relation and taking the difference of squares gives a nonzero integer
multiple of the modulus whenever the second relation has a linear term.
The case of a zero linear term keeps the unsquared determinant, including
its cancellations and the possibility of exact equality.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Concentration

variable {M V X s : ℕ} {A B C a b : ℤ}

private theorem gap_int (low : 2≤s) (gap : 2*V+(s-2)=s*X^2) :
    (s:ℤ)*X^2 = 2*V+(s-2) := by
  have h := congrArg (fun t : ℕ => (t:ℤ)) gap
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub low,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] at h
  exact h.symm

private theorem norm_ne {t : ℤ} (low : 2<s) (hb : B≠0) :
    t^2 - (s:ℤ)*(s-2)*B^2 ≠ 0 := by
  intro bad
  have e := sub_eq_zero.mp bad
  have div : B∣t := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp (by rw [e];exact dvd_mul_left _ _)
  obtain ⟨k,rfl⟩ := div
  rw [mul_pow,mul_comm] at e
  have k2 := mul_right_cancel₀ (pow_ne_zero 2 hb) e
  have left : ((s:ℤ)-2)^2<k^2 := by rw [k2];nlinarith only [show (2:ℤ)<s by omega]
  have right : k^2<((s:ℤ)-1)^2 := by rw [k2];nlinarith only []
  have l : (k.natAbs:ℤ)^2=k^2 := by
    rw [←Nat.cast_pow,←Int.natAbs_pow,Int.natAbs_of_nonneg (sq_nonneg _)]
  have a : (s:ℤ)-2 < k.natAbs := by
    by_contra! h
    nlinarith only [left,h,l,show 0≤(k.natAbs:ℤ) by omega]
  nlinarith only [l,right,show (s:ℤ)-1≤k.natAbs by omega,show 1≤(s:ℤ) by omega]

/-- Divisibility of the resultant. The modulus can be any common divisor. -/
theorem quadratic_dvd (low : 2≤s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (root : (M:ℤ) ∣ A*X^2+B*X+C) :
    (M:ℤ) ∣ ((s:ℤ)*(A+C)-2*A)^2-s*(s-2)*B^2 := by
  have v := Int.natCast_dvd_natCast.mpr dv
  let t := (s:ℤ)*(A+C)-2*A
  have d : (M:ℤ) ∣ t+s*B*X := by
    rw [show t+s*B*X=(s:ℤ)*(A*X^2+B*X+C)-2*A*V by
      unfold t
      linarith only [congrArg (fun z : ℤ => A*z) (gap_int low gap)]]
    exact Int.dvd_sub (dvd_mul_of_dvd_right root _) (dvd_mul_of_dvd_right v _)
  change (M:ℤ) ∣ t^2-s*(s-2)*B^2
  rw [show t^2-s*(s-2)*B^2=(t+s*B*X)*(t-s*B*X)+2*s*B^2*V by
    linarith only [congrArg (fun z : ℤ => (s:ℤ)*B^2*z) (gap_int low gap)]]
  exact Int.dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_right v _)

/-- Every quadratic with a nonzero linear term gives a test without
any exception for an exactly vanishing resultant. -/
theorem quadratic_bound (low : 2<s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (root : (M:ℤ) ∣ A*X^2+B*X+C) (hb : B≠0) :
    M ≤ (((s:ℤ)*(A+C)-2*A)^2-s*(s-2)*B^2).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (norm_ne low hb))
    (Int.natAbs_dvd_natAbs.mpr (quadratic_dvd low.le gap dv root))

/-- A short signed relation on X² must represent the exact ratio (s−2)/s. -/
theorem signed_dvd (low : 2≤s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (rel : b*X^2 ≡ a [ZMOD M]) : (M:ℤ) ∣ (s:ℤ)*(a-b)+2*b := by
  rw [show (s:ℤ)*(a-b)+2*b=(s:ℤ)*(a-b*X^2)+2*b*V by
    linarith only [congrArg (fun z : ℤ => b*z) (gap_int low gap)]]
  exact Int.dvd_add (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp rel) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr dv) _)

theorem signed_bound (low : 2≤s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (rel : b*X^2 ≡ a [ZMOD M]) (ne : (s:ℤ)*a≠(s-2)*b) :
    M ≤ ((s:ℤ)*(a-b)+2*b).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (by intro h;apply ne;linarith only [h]))
    (Int.natAbs_dvd_natAbs.mpr (signed_dvd low gap dv rel))

theorem signed_exact (low : 2≤s) (gap : 2*V+(s-2)=s*X^2) (dv : M∣V)
    (rel : b*X^2 ≡ a [ZMOD M]) (small : s*(a-b).natAbs+2*b.natAbs<M) :
    (s:ℤ)*a=(s-2)*b := by
  by_contra ne
  have h := (signed_bound low gap dv rel ne).trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul] at h
  exact small.not_ge h

#print axioms quadratic_bound
#print axioms signed_bound
#print axioms signed_exact

end ErdosWoods.Three.Benelux.Concentration
