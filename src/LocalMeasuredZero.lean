import LocalPositive

/-!
# Measured places with zero weight

At p = 2 and e ≥ 2 the improved sixth-root bound applies. At e = 1
the twelfth-root estimate already suffices. There are no other cases
with e positive and weight zero.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
variable {p : ℕ} [hp : Fact p.Prime] {q : Ratio} {u : PadicAlgCl p}

theorem fourth_integral (h : q.Primitive) (he : 2 ≤ q.z.factorization 2) :
    VBound 2 (((q.value-1)/4:ℚ):PadicAlgCl 2) 0 := by
  have z := difference (p:=2) h (by omega : 0 < q.z.factorization 2)
  have four := (VExact.self (p:=2)).pow 2
  norm_num at four
  push_cast
  apply (z.div four).bound.mono
  have le : (2:ℝ) ≤ q.z.factorization 2 := by exact_mod_cast he
  linarith

theorem twelfth_unit (h : q.Primitive) (he : 0 < q.z.factorization p)
    (ht : u^12 = (q.value:PadicAlgCl p)) :
    JExact u 0 (-(padicValNat p 12:ℝ)) := by
  have hu := unit_value (p:=p) h he
  simpa using exact_power (by decide : 12 ≠ 0) ht hu

theorem measured_zero (h : q.Primitive) (he : 0 < q.z.factorization p)
    (hw : effWeight p (q.z.factorization p) = 0) (ht : u^12 = (q.value:PadicAlgCl p)) :
    JExact u 0 (measuredFloor p (q.z.factorization p) - delta p) := by
  have h12 := twelfth_unit h he ht
  rw [measuredFloor,exceptionalFloor,hw]
  rcases small_or_large hp.out with rfl|rfl|hl
  · by_cases one : q.z.factorization 2 = 1
    · norm_num [delta,twelve,one] at h12 ⊢
      exact h12
    have h6 := sixth_unit (measured_root h he ht) ht (fourth_integral h (by omega))
    norm_num [delta,six,one] at h6 ⊢
    exact h6
  · have hmax : (q.z.factorization 3:ℝ) ≤ (3:ℝ)/2 := by
      have hmin : (deficit 3 (q.z.factorization 3):ℝ) ≤ (3:ℝ)/2 := by
        unfold deficit
        simp
      unfold effWeight at hw
      linarith
    have one : q.z.factorization 3 = 1 := by
      by_contra ne
      have : (2:ℝ) ≤ q.z.factorization 3 := by exact_mod_cast (by omega : 2 ≤ q.z.factorization 3)
      linarith
    norm_num [delta,twelve,one] at h12 ⊢
    exact h12
  rw [effWeight_large hl,Nat.cast_eq_zero] at hw
  exact absurd hw he.ne'

#print axioms measured_zero
end ErdosWoods.Comparison.Orders.Local
