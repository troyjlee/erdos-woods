module

public import Grid.Comparison.SixOverlap
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prime-power enumeration and nonnegative contact multiplicities

Only powers p^e up to the largest frequency are needed. There are
no repeated prime-exponent pairs. Above that cutoff every reciprocal
overlap is empty.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Spectral
namespace Contacts
variable {s : Size} {p e q : ℕ}

def powers (s : Size) : List (ℕ × ℕ) :=
  (((List.range (limit s+1)).filter (fun p => decide (Nat.Prime p))) ×ˢ
    (List.range 10)).filter (fun v => decide (0 < v.2 ∧ v.1^v.2 ≤ limit s))

theorem powers_nodup (s : Size) : (powers s).Nodup := by
  unfold powers
  exact ((List.nodup_range.filter _).product List.nodup_range).filter _

theorem powers_mem : (p,e) ∈ powers s ↔ p.Prime ∧ 0 < e ∧ p^e ≤ limit s := by
  simp only [powers,List.mem_filter,List.mem_product,List.mem_range,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1.1.2,h.2⟩
  rintro ⟨hp,he,hq⟩
  have le := (pow_le_pow_right₀ hp.one_le he).trans hq
  rw [pow_one] at le
  have hlim : limit s ≤ 611 := by cases s <;> decide +kernel
  have h10 : e < 10 := by
    by_contra! h
    have h1 := pow_le_pow_left' hp.two_le 10
    have h2 := pow_le_pow_right₀ hp.one_le h
    have h3 : 2^10 ≤ 611 := h1.trans (h2.trans (hq.trans hlim))
    exact absurd h3 (by decide)
  exact ⟨⟨⟨Nat.lt_succ_of_le le,hp⟩,h10⟩,he,hq⟩

theorem below {I J : Segment} (h : limit s ≤ q) (hi : I.Good s) (hj : J.Good s) :
    weighted q I J = 0 := by
  have ha := Nat.mul_le_mul h hj.1
  rw [Nat.mul_comm (limit s)] at ha
  exact outside (Or.inl (hi.2.2.1.trans ha))

theorem disjoint (h : limit s ≤ q) {k l : ℕ} (hk : k = 1 ∨ k = 5)
    (hl : l = 1 ∨ l = 5) : T s k l q = 0 := by
  rw [double_sum s k l q hl]
  have z (I : Segment) (hi : I ∈ column s k) :
      ((column s l).map (weighted q I)).sum = 0 := by
    rw [List.map_congr_left (fun J hj =>
      below h ((column_check s hk).2 I hi) ((column_check s hl).2 J hj))]
    simp
  rw [List.map_congr_left z]
  simp

theorem sum_nonneg {α : Type} (xs : List α) (f : α → ℚ) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (h _ (by simp)) (ih (fun y hy => h _ (List.mem_cons_of_mem _ hy)))

theorem T_nonneg (s : Size) {k l : ℕ} (hk : k = 1 ∨ k = 5) (hl : l = 1 ∨ l = 5)
    (hq : 0 < q) : 0 ≤ T s k l q := by
  rw [double_sum s k l q hl]
  apply sum_nonneg
  intro I hi
  apply sum_nonneg
  intro J hj
  unfold weighted
  rw [overlap_eq ((column_check s hk).2 I hi) ((column_check s hl).2 J hj) hq]
  exact mul_nonneg (by positivity) (le_max_left _ _)

end Contacts
end ErdosWoods.Comparison.Four.Spectral
