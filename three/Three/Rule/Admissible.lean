import Three.Rule.TargetCost

/-!
# Admissibility at the arithmetic precision R¹²

The labels, denominators and numerators are determined before p
is selected. Only the rational target depends on q.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Rule
open Simultaneous Threshold Ambient Bridge
open ErdosWoods.Three.Grouped (Slot Data weight)
open w439130 w439130.w873140 w357961.w560388
open w357961.w560388.w846893
open w357961.w560388.w779380 (w756867)

variable {N p q : ℕ} [Fact p.Prime] {L : ℝ} {t : ℤ}

open Real
variable {H J : ℝ}


theorem small_budget (i : Axis) {y : ℤ} (high : cutoff ≤ H) (small : v023688 y ≤ 100000) :
    0 ≤ ((coeff i:ℝ) - 1/scale) * (7*H) ∧ charge * v023688 y ≤ 7*H := by
  have h := cutoff_large.trans high
  refine ⟨mul_nonneg (by linarith only [tiny,(coeff_range i).1])
    (by linarith only [h]),?_⟩
  have le := mul_le_mul_of_nonneg_left small charge_pos.le
  linarith only [le,h,grid_room high]

theorem point_budget (a : Data N) (hn : 2 ≤ N) (high : cutoff ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10) (v : Label) (i : Axis) :
    powers a q v i * log q ≤ ((coeff i:ℝ) - 1/scale) * (7*log N) ∧
    charge * (v023688 (nums a q v i) - powers a q v i * log q) ≤ 7*log N := by
  cases v with
  | orig =>
    simp only [nums,powers,Pi.zero_apply,Nat.cast_zero,zero_mul,sub_zero]
    exact small_budget i high (by norm_num [v023688])
  | node j =>
    simp only [nums,powers,Pi.zero_apply,Nat.cast_zero,zero_mul,sub_zero]
    exact small_budget i high (small_cost a j i)
  | goal =>
    refine ⟨fits_weight a hn high hq qt i,?_⟩
    rw [nums,powers]
    have b := mul_le_mul_of_nonneg_left (num_cost a hn hq i) charge_pos.le
    linarith only [b,log_q high hq qt,cutoff_large.trans high]

theorem factor_budget (a : Data N) (hn : 2 ≤ N) (high : cutoff ≤ log N)
    (avoid : ¬(q:ℤ) ∣ (Grouped.cubic N:ℤ)) :
    0 < num a q .W ∧ ¬(q:ℤ) ∣ num a q .W ∧
    2*v023688 (num a q .W) ≤ ((coeff .W:ℝ) - 1/scale) * (7*log N) := by
  have nz := Nat.pos_of_dvd_of_pos a.dvd (Grouped.cubic_pos hn)
  rw [num,intHeight_nat nz]
  refine ⟨by exact_mod_cast nz,fun h => avoid (h.trans (by exact_mod_cast a.dvd)),?_⟩
  change _ ≤ (heights .W - 1/scale) * _
  have c := cutoff_large.trans high
  have b := mul_le_mul_of_nonneg_right tiny (by linarith only [c] : 0 ≤ log N)
  simp only [heights,scaled]
  push_cast
  linarith only [a.upper hn,b,c]

private theorem relax {x y : ℝ} {D : ℕ} (hd : D ≤ charge)
    (hy : 0 ≤ y) (h : charge*x ≤ y) : D*x ≤ y := by
  by_cases hx : 0 ≤ x
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hx).trans h
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hx)).trans hy

theorem admissible {D : ℕ} (hd : D ≤ charge) (a : Data N) (hn : 2 ≤ N) (high : cutoff ≤ log N)
    (hq : 1 < q) (qt : (q:ℝ) ≤ 2*(7*log N)^10)
    (avoid : ¬(q:ℤ) ∣ (Grouped.cubic N:ℤ)) :
    E.w077423 table D (7*log N) q (nums a q) (powers a q) := by
  constructor
  · rfl
  · intro v i
    obtain ⟨h,k⟩ := point_budget a hn high hq qt v i
    exact ⟨h,relax hd (by linarith only [cutoff_large.trans high]) k⟩
  · intro v hv
    change v ≠ Label.goal at hv
    cases v
    · rfl
    · exact (hv rfl).elim
    rfl
  · intro r hr i
    obtain rfl := one_rule hr
    exact .inl rfl
  intro r hr
  obtain rfl := one_rule hr
  refine ⟨?_,List.pairwise_singleton _ factor⟩
  intro f hf
  obtain rfl := one_factor hf
  obtain ⟨pos,away,_⟩ := factor_budget a hn high avoid
  refine ⟨pos,away,?_⟩
  have nz := Nat.pos_of_dvd_of_pos a.dvd (Blocks.cubic_pos hn)
  change v023688 (num a q .W) ≤ 7*log N
  rw [num,intHeight_nat nz]
  linarith only [a.upper hn,cutoff_large.trans high]

theorem paper_charge : R^12 ≤ charge := by decide +kernel

#print axioms admissible
end ErdosWoods.Three.Rule
