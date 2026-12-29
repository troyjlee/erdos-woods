import Three.BeneluxVieta
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Descent to the two initial conditions

For fixed v, evaluate the quadratic at v and at −v. The signs are
opposite in the range of interest, so exactly one root has absolute
value below |v|. Replace the larger coordinate by this root.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem opposite {z u v : ℤ} (h : Law z u v)
    (hz : 0 < z ∨ z ≤ -4 ∧ v < 0) (hv : v ≠ 0) (h₁ : v ≠ 1) :
    (v^2-u^2)*(v^2-(other z u v)^2) < 0 := by
  have l : (v-u)*(v-other z u v) = v*(4*v+z*(v-2)) := by
    unfold Law N at h; unfold other
    linear_combination -h
  have r : (v+u)*(v+other z u v) = -z*v^2 := by
    unfold Law N at h; unfold other
    linear_combination -h
  rw [show (v^2-u^2)*(v^2-(other z u v)^2) =
    ((v-u)*(v-other z u v))*((v+u)*(v+other z u v)) by ring,l,r]
  have sq := sq_pos_of_ne_zero hv
  rcases hz with pos|⟨neg,sm⟩
  · apply mul_neg_of_pos_of_neg _ (mul_neg_of_neg_of_pos (neg_neg_of_pos pos) sq)
    rcases lt_or_gt_of_ne hv with a|a
    · exact mul_pos_of_neg_of_neg a (by nlinarith [mul_neg_of_pos_of_neg pos (by omega : v-2 < 0)])
    · exact mul_pos a (by nlinarith [mul_nonneg pos.le (by omega : 0 ≤ v-2)])
  · apply mul_neg_of_neg_of_pos _ (mul_pos (by omega) sq)
    apply mul_neg_of_neg_of_pos sm
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show z+4 ≤ 0 by omega) sm.le]

private theorem reduce {z u v : ℤ} (h : Law z u v)
    (hz : 0 < z ∨ z ≤ -4 ∧ v < 0) (hv : v ≠ 0) (h₁ : v ≠ 1)
    (le : v.natAbs ≤ u.natAbs) : (other z u v).natAbs < v.natAbs := by
  have hl : |v| ≤ |u| := by
    rw [← Int.natCast_natAbs,←Int.natCast_natAbs]; omega
  have nonpos : v^2-u^2 ≤ 0 := sub_nonpos.mpr (sq_le_sq.mpr hl)
  have lt : (other z u v)^2 < v^2 := by
    by_contra! he
    exact (opposite h hz hv h₁).not_ge
      (mul_nonneg_of_nonpos_of_nonpos nonpos (sub_nonpos.mpr he))
  have hit := sq_lt_sq.mp lt
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at hit
  omega

private theorem neg_next {z u v : ℤ} (h : Law z u v)
    (neg : z ≤ -4) (sm : v < 0) : other z u v ≤ 0 := by
  have e := h.rotate
  unfold Law N at e
  by_contra! high
  have hit : 0 < v+other z u v-v*other z u v := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg sm.le (by omega : 0 ≤ other z u v - 1)]
  exact (mul_neg_of_neg_of_pos (by omega : z < 0) hit).not_ge (e ▸ sq_nonneg _)

private theorem zero {z v : ℤ} (h : Law z 0 v) : Shape z 0 v := by
  have key : v*(v-z) = 0 := by
    unfold Law N at h
    linear_combination h
  right; left
  rcases mul_eq_zero.mp key with a|a
  · exact ⟨0,rfl,by rw [a]; rfl⟩
  · exact ⟨1,rfl,by rw [sub_eq_zero.mp a]; simp [orbit,other]⟩

private theorem step {z u v : ℤ} (h : Law z u v)
    (hz : 0 < z ∨ z ≤ -4 ∧ u ≤ 0 ∧ v ≤ 0)
    (le : v.natAbs ≤ u.natAbs) : Shape z u v := by
  by_cases hv : v = 0
  · subst v; exact (zero h.symm).symm
  by_cases h₁ : v = 1
  · subst v; exact .inl (regular_one _).symm
  have short := reduce h (by omega) hv h₁ le
  have hz' : 0 < z ∨ z ≤ -4 ∧ v ≤ 0 ∧ other z u v ≤ 0 := by
    rcases hz with a|⟨a,_,b⟩
    · exact .inl a
    · exact .inr ⟨a,b,neg_next h a (by omega)⟩
  exact Shape.back h (step h.rotate hz' short.le) hv
termination_by v.natAbs

/-- Every solution in either large regime comes from a unit coordinate
or from the orbit with two adjacent zeroes. -/
theorem descend {z u v : ℤ} (h : Law z u v)
    (hz : 0 < z ∨ z ≤ -4 ∧ u ≤ 0 ∧ v ≤ 0) : Shape z u v := by
  rcases le_total v.natAbs u.natAbs with a|a
  · exact step h hz a
  · exact (step h.symm (by omega) a).symm

#print axioms descend
end ErdosWoods.Three.Benelux.Vieta
