import SelectedWeights

/-!
# Flags selected from a rational row

Only positive weights enter stability. This distinction matters at
primes dividing the denominator, where the distance to a fixed root
of unity can exceed one. We retain those primes with zero weight in
the common finite set used for all the local comparisons.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

variable {E : Type*} [Field E] [NumberField E]
namespace Flags
variable (f : Flags E)

def positive : Flags E where
  places := f.places.filter (fun v => 0 < f.weight v)
  root := f.root
  weight := f.weight
  nonneg _ hv := (mem_filter.mp hv).2.le
  twelfth v hv := f.twelfth v (mem_filter.mp hv).1

theorem positive_total : f.positive.total = f.total := by
  refine sum_subset (filter_subset ..) fun v hv hv' => ?_
  have h : f.weight v = 0 := (le_of_not_gt fun h => hv' (mem_filter.mpr ⟨hv,h⟩)).antisymm
    (f.nonneg v hv)
  exact mul_eq_zero_of_right _ h

theorem positive_part (z : E) (u : Fin 2 → E) :
    f.positive.part z u = f.part z u := by
  unfold part
  apply sum_subset
  · exact filter_subset_filter _ (filter_subset ..)
  intro v hv hv'
  obtain ⟨hm,ha⟩ := mem_filter.mp hv
  have h : f.weight v = 0 := (le_of_not_gt fun h =>
    hv' (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,h⟩,ha⟩)).antisymm (f.nonneg v hm)
  exact mul_eq_zero_of_right _ h

end Flags

namespace Selected
variable {q : Ratio}

/-- A local flag with contact rate h/6 pays h log p / 6. -/
def flagRate (q : Ratio) (p : ℕ) : ℝ := rate q p * log p / 6

theorem flagRate_nonneg (q : Ratio) {p : ℕ} (hp : p.Prime) : 0 ≤ flagRate q p :=
  div_nonneg (mul_nonneg (rate_nonneg q p) (log_nonneg (by exact_mod_cast hp.one_le)))
    (by norm_num)

theorem rate_pos {p : ℕ} (h : 0 < flagRate q p) : 0 < rate q p := by
  exact lt_of_le_of_ne (rate_nonneg _ _) fun eq => by simp [flagRate,← eq] at h

theorem deficit_budget (A : Finset ℕ) (e : ℕ → ℕ) :
    ∑ p ∈ A, (deficit p (e p):ℝ)*log p ≤ 3*log 2 + 3/2*log 3 := by
  have two : 0 ≤ log 2 := log_nonneg (by norm_num)
  have three : 0 ≤ log 3 := log_nonneg (by norm_num)
  apply le_trans (b := ∑ p ∈ A, ((if p=2 then 3*log 2 else 0) +
                                  (if p=3 then 3/2*log 3 else 0)))
  · apply sum_le_sum
    intro p _
    by_cases h : p = 2
    · subst p
      simp only [deficit,ite_true,ite_false,show 2 ≠ (3:ℕ) by decide,add_zero,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (e 2) 3) two
    by_cases h' : p = 3
    · subst p
      simp only [deficit,h,ite_false,ite_true,zero_add,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (by
        have l := (Rat.cast_le (K:=ℝ)).mpr (min_le_right (e 3:ℚ) (3/2))
        norm_num only [Rat.cast_div,Rat.cast_ofNat] at l
        exact l) three
    simp [deficit,h,h']
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  apply add_le_add <;> split <;> first | exact le_rfl | positivity

end Selected

namespace Radicals
open Selected
variable {q : Ratio} (r : Radicals q.value E)

def selectedFlags (A : Finset ℕ) : Flags E where
  places := points E A
  root v := if 0 < rate q v.resPrime.val then r.nearest v else 1
  weight v := flagRate q v.resPrime.val
  nonneg v _ := flagRate_nonneg _ v.resPrime.property
  twelfth v _ := by split; exact r.nearest_pow v; exact one_pow _

theorem selectedFlags_root (A : Finset ℕ) (v : FinPlace E)
    (h : 0 < rate q v.resPrime.val) : (r.selectedFlags A).root v = r.nearest v :=
  ite_eq_left h

theorem selectedFlags_trivial (A : Finset ℕ) (v : FinPlace E)
    (h : rate q v.resPrime.val = 0) : (r.selectedFlags A).root v = 1 :=
  ite_eq_right (not_lt.mpr h.le)

theorem selectedFlags_close (A : Finset ℕ) (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (v : FinPlace E) (hv : v ∈ (r.selectedFlags A).positive.places) :
    6 * (r.selectedFlags A).positive.weight v ≤
      -log (v.abv (r.U-(r.selectedFlags A).positive.root v)) := by
  have hr := rate_pos (q:=q) (p:=v.resPrime.val) (mem_filter.mp hv).2
  change 6 * (rate q v.resPrime.val * log v.resPrime.val / 6) ≤
    -log (v.abv (r.U-(r.selectedFlags A).root v))
  rw [r.selectedFlags_root A v hr,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact r.measured_rate v hq ht hr

theorem selectedFlags_total {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    (r.selectedFlags A).total = ∑ p ∈ A, flagRate q p :=
  weight_sum E hA (flagRate q)

theorem selectedFlags_lower {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    (sumZ : (∑ p ∈ A, (q.z.factorization p:ℝ)*log p) = log q.z)
    (hq : q.Primitive) (small : 2^36*q.a ≤ q.b) :
    (log q.b - 0.01 - 3*log 2 - 3/2*log 3)/6 ≤ (r.selectedFlags A).total := by
  rw [r.selectedFlags_total hA]
  unfold flagRate rate effWeight
  simp_rw [sub_mul]
  rw [← sum_div,sum_sub_distrib,sumZ]
  linarith only [deficit_budget A (q.z.factorization),Ratio.log_difference hq small]

end Radicals
#print axioms Radicals.selectedFlags_lower
#print axioms Radicals.selectedFlags_close
end ErdosWoods.Comparison.Orders
