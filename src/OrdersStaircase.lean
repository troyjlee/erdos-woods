import OrdersPivot

/-!
# Adding orders to the rows of a symmetric power

Choose the least row index at maximal height and remove a single unit.
The order removed can be restored as a leading pivot in the next step.
Both constant shifts and the row-index profile are admissible.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Comparison.Orders.Symmetric
open Finset

variable {n : ℕ}

/-- An increasing profile with step size at most one. -/
def Stair (d : Rows n → ℕ) := ∀ i k, d i ≤ d k + (i.val - k.val)

theorem stair_index (n : ℕ) : Stair (fun i : Rows n => i.val) := by
  intro i k
  dsimp only
  omega

theorem stair_const (n m : ℕ) : Stair (fun _ : Rows n => m) := by
  intro i k
  dsimp only
  omega

def bump (d : Rows n → ℕ) (a : Rows n) (k : Rows n) := d k + if k = a then 1 else 0

@[simp] theorem bump_self (d : Rows n → ℕ) (a : Rows n) : bump d a a = d a + 1 := by
  simp [bump]

theorem bump_other (d : Rows n → ℕ) {a k : Rows n} (h : k ≠ a) : bump d a k = d k := by
  simp [bump,h]

theorem bump_sum (d : Rows n → ℕ) (a : Rows n) :
    (∑ k, bump d a k) = (∑ k, d k)+1 := by
  simp [bump,sum_add_distrib]

theorem Stair.front {d : Rows n → ℕ} (h : Stair d) (he : ¬∀ k, d k = 0) :
    ∃ (e : Rows n → ℕ) (a : Rows n), d = bump e a ∧ Stair e := by
  classical
  obtain ⟨w,-,hw⟩ := exists_max_image univ d univ_nonempty
  have hm (i) := hw i (mem_univ i)
  let S := univ.filter fun i => d i = d w
  have hS : S.Nonempty := ⟨w,by simp [S]⟩
  let a := S.min' hS
  have ha : d a = d w := (mem_filter.mp (min'_mem S hS)).2
  have hmin (i) (hi : d i = d w) : a ≤ i := min'_le S i (by simp [S,hi])
  have hpos : 0 < d a := by
    by_contra! hz
    exact he (fun i => Nat.eq_zero_of_le_zero ((hm i).trans (ha.symm.le.trans hz)))
  let e := fun i => d i - if i = a then 1 else 0
  refine ⟨e,a,funext fun i => ?_,?_⟩
  · unfold bump e
    split <;> grind
  · intro i k
    have hi := h i k
    have hu := hm i
    unfold e
    by_cases hik : i = a
    · subst i
      by_cases hka : k = a
      · subst k
        simp
      · simp [hka]
        omega
    by_cases hka : k = a
    · subst k
      simp only [ite_true, ite_eq_right hik, Nat.sub_zero]
      by_cases hm' : d i = d w
      · have : a.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne (hmin i hm') (Ne.symm hik))
        omega
      omega
    simpa [hik,hka] using hi

theorem Stair.induct {motive : (Rows n → ℕ) → Prop}
    (hz : motive 0)
    (hs : ∀ e a, Stair (bump e a) → motive e → motive (bump e a))
    (d : Rows n → ℕ) (h : Stair d) : motive d := by
  by_cases he : ∀ k, d k = 0
  · rwa [show d = 0 from funext he]
  obtain ⟨e,a,hd,ht⟩ := h.front he
  rw [hd] at h ⊢
  exact hs e a h (Stair.induct hz hs e ht)
termination_by ∑ i, d i
decreasing_by rw [hd,bump_sum]; omega

#print axioms Stair.induct
end ErdosWoods.Comparison.Orders.Symmetric
