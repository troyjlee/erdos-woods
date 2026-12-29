import Three.Blocks.BinaryParts
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound for every mixture of rows with largest weight at most 24

One use of a subset of (1, a, b) increases each of the three multiplicities
by at most one. Thus a representation using n subsets implies Covers.
We need only this necessary condition, even if a different representation
is chosen for every exponent. The eight tests below give a lower bound
for arbitrary real mixture weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace ErdosWoods.Three.Grouped
namespace Catalogue

def Covers (a b e n : ℕ) : Prop :=
  ∃ x y z : ℕ, x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ e = x + a*y + b*z

/-- For each possible multiplicity z of the last weight, the remainder
is at most (a+1)n and its residue modulo a is at most n. -/
private def trial (a b e z : ℕ) : ℕ :=
  let r := e - b*z
  max z (max ((r+a)/(a+1)) (r%a))

private def scan (a b e : ℕ) : ℕ → ℕ
  | 0 => trial a b e 0
  | j+1 => min (scan a b e j) (trial a b e (j+1))

private def lower (a b e : ℕ) := scan a b e (e/b)

private theorem scan_le {a b e j z : ℕ} (hz : z ≤ j) :
    scan a b e j ≤ trial a b e z := by
  induction j with
  | zero => simp [show z = 0 by omega, scan]
  | succ j ih =>
    rw [scan]
    rcases Nat.eq_or_lt_of_le hz with rfl | lt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (by omega))

private theorem lower_le {a b e n : ℕ} (hb : 0 < b) (h : Covers a b e n) :
    lower a b e ≤ n := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  have hzb : z ≤ e/b := (Nat.le_div_iff_mul_le hb).2 (by rw [mul_comm]; omega)
  apply (scan_le (a := a) hzb).trans
  unfold trial
  dsimp only
  rw [show e - b*z = x+a*y by omega, Nat.add_mul_mod_self_left]
  refine max_le hz (max_le ?_ ((Nat.mod_le x a).trans hx))
  rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.add_mul, Nat.one_mul]
  have := Nat.mul_le_mul_left a hy
  omega

private theorem large_le {a b n : ℕ} (h : Covers a b 81995761 n) :
    81995760 / (1+a+b) ≤ n := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  apply Nat.div_le_of_le_mul
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have := Nat.mul_le_mul_left a hy
  have := Nat.mul_le_mul_left b hz
  omega

private theorem tests : ∀ a b : Fin 25, 0 < a.val → a.val < b.val →
    33711731 ≤ 8932538 * lower a b 2 + 6358302 * lower a b 4 +
      106981 * lower a b 7 + 1940064 * lower a b 8 + 628474 * lower a b 15 +
      97020 * lower a b 22 + 89320 * lower a b 29 + 81995760 / (1+a.val+b.val) := by
  decide +kernel

private theorem row_bound {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 24)
    (n : ℕ → ℕ) (h : ∀ e, 0 < e → Covers a b e (n e)) :
    33711731 ≤ 8932538 * n 2 + 6358302 * n 4 + 106981 * n 7 + 1940064 * n 8 +
      628474 * n 15 + 97020 * n 22 + 89320 * n 29 + n 81995761 := by
  have lo := tests ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab
  have small (e : ℕ) (he : 0 < e) := lower_le (ha.trans hab) (h e he)
  have big := large_le (h 81995761 (by decide))
  dsimp only at lo
  linarith only [lo, small 2 (by decide), small 4 (by decide), small 7 (by decide),
    small 8 (by decide), small 15 (by decide), small 22 (by decide), small 29 (by decide), big]

private noncomputable def score (f : ℕ → ℝ) : ℝ :=
  8932538 * f 2 + 6358302 * f 4 + 106981 * f 7 + 1940064 * f 8 +
  628474 * f 15 + 97020 * f 22 + 89320 * f 29 + f 81995761

/-- Even allowing arbitrary real weights on any finite family of rows,
the least possible upper slope in whole parts per million is at least 113106. -/
theorem slope_floor {ι : Type*} [Fintype ι] (a b : ι → ℕ) (w : ι → ℝ)
    (n : ι → ℕ → ℕ) (p : ℕ)
    (rows : ∀ i, 0 < a i ∧ a i < b i ∧ b i ≤ 24)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (rep : ∀ i e, 0 < e → Covers (a i) (b i) e (n i e))
    (cap : ∀ e : ℕ, 0 < e →
      1000000 * (∑ i, w i * n i e) ≤ 1000000 + (p : ℝ) * ((e : ℝ) - 1)) :
    113106 ≤ p := by
  let avg (e : ℕ) := ∑ i, w i * n i e
  have lo : (33711731:ℝ) ≤ score avg := by
    calc
      (33711731:ℝ) = ∑ i, w i * 33711731 := by rw [← Finset.sum_mul, total, one_mul]
      _ ≤ ∑ i, w i * score (fun e => n i e) := by
        apply Finset.sum_le_sum
        intro i _
        refine mul_le_mul_of_nonneg_left ?_ (hw i)
        dsimp only [score]
        obtain ⟨ha,hab,hb⟩ := rows i
        exact_mod_cast row_bound ha hab hb (n i) (rep i)
      _ = score avg := by
        unfold score avg
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have upper (e : ℕ) (he : 0 < e) :
      1000000 * avg e ≤ 1000000 + (p:ℝ) * ((e:ℝ) - 1) := cap e he
  have bound : (15559031:ℝ) * 1000000 ≤ 137562554 * p := by
    unfold score at lo
    have u0 := upper 2 (by decide)
    have u1 := upper 4 (by decide)
    have u2 := upper 7 (by decide)
    have u3 := upper 8 (by decide)
    have u4 := upper 15 (by decide)
    have u5 := upper 22 (by decide)
    have u6 := upper 29 (by decide)
    have u7 := upper 81995761 (by decide)
    norm_num at u0 u1 u2 u3 u4 u5 u6 u7
    linarith only [lo, u0, u1, u2, u3, u4, u5, u6, u7]
  have : 15559031 * 1000000 ≤ 137562554 * p := by exact_mod_cast bound
  omega


/-- A price p in parts per million is feasible when every exponent can
be covered with weighted mean at most 1 + p(e-1)/1000000. -/
def Feasible (p : ℕ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → ℕ) (w : Fin m → ℝ) (n : Fin m → ℕ → ℕ),
    (∀ i, 0 < a i ∧ a i < b i ∧ b i ≤ 24) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i e, 0 < e → Covers (a i) (b i) e (n i e)) ∧
    (∀ e : ℕ, 0 < e →
      1000000 * (∑ i, w i * n i e) ≤ 1000000 + (p : ℝ) * ((e : ℝ) - 1))

private theorem selected_cover (i : Row) (e : ℕ) :
    Covers (weight i 1) (weight i 2) e (∑ c, count i e c) := by
  let occ (j : Slot) := ∑ c, mask c j * count i e c
  have bit : ∀ c j, mask c j ≤ 1 := by decide +kernel
  have le (j : Slot) : occ j ≤ ∑ c, count i e c := by
    apply Finset.sum_le_sum
    intro c _
    simpa using Nat.mul_le_mul_right (count i e c) (bit c j)
  refine ⟨occ 0, occ 1, occ 2, le 0, le 1, le 2, ?_⟩
  refine (represent i e).symm.trans ?_
  unfold occ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [← covered i c, Fin.sum_univ_three, (valid i).1]
  ring

theorem attained : Feasible 113106 := by
  refine ⟨8, (fun i => weight i 1), (fun i => weight i 2),
    (fun i => (copies i : ℝ) / 1000000), (fun i e => ∑ c, count i e c),
    ?_, ?_, ?_, fun i e _ => selected_cover i e, ?_⟩
  · exact fun i => ⟨positive i 1, (valid i).2.1 (by decide : (1:Slot) < 2),
      (ranges i).2.2.2⟩
  · exact fun i => div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_copies]
    norm_num
  · intro e _
    have bound : (∑ i, (copies i : ℝ) * (↑(∑ c, count i e c) : ℝ)) ≤
        113106 * (e:ℝ) + 886894 := by exact_mod_cast total e
    convert bound using 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · push_cast
      ring

/-- Exact integer optimum of the relaxed covering problem, attained
by the actual eight-row subset decompositions. -/
theorem optimal : IsLeast {p : ℕ | Feasible p} 113106 := by
  refine ⟨attained, ?_⟩
  rintro p ⟨m, a, b, w, n, rows, hw, total, rep, cap⟩
  exact slope_floor a b w n p rows hw total rep cap

#print axioms slope_floor
#print axioms optimal
end Catalogue
end ErdosWoods.Three.Grouped
