import SelectedCascadeReach

/-!
# Uniform slack for off-diagonal entries
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Ledger.Flight

variable {N : ℕ} {f : Flight N} {i : Fin N}

theorem low_split {r : ℝ} :
    f.low i.castSucc r ≤ f.start i.castSucc r ∨
    (f.low i.castSucc r ≤ f.curve.level i.castSucc ∧
     f.low i.castSucc r ≤ f.curve.level i.succ + f.edge i.succ / r) := by
  have h₁ := f.curve.cap_le_line r i.castSucc
  have h₂ := f.curve.cap_le_line r i.succ
  rw [Sensor.Curve.line] at h₁ h₂
  rw [low,edge_succ,sub_div]
  unfold start
  grind

theorem Margin.create (hf : f.Sound) {B M c : ℝ}
    (hu : 0 ≤ f.level i.castSucc) (hB : 0 ≤ B)
    (ha : f.curve.level i.castSucc - f.level i.castSucc ≤ c)
    (hb : f.curve.level i.succ - f.level i.succ ≤ c)
    (hp : 0 ≤ c) (hm : c*M ≤ B)
    (hd : f.curve.level i.succ ≤ f.level i.castSucc)
    (he : f.edge i.succ + f.rank i.castSucc ≤
        (f.level i.castSucc - f.curve.level i.succ) * M) :
    f.Margin i B := by
  have aux (r : ℝ) (hr : 0 < r) :
      f.low i.castSucc r ≤ f.start i.castSucc r ∨
      (f.low i.castSucc r ≤ f.level i.castSucc + B/r ∧
       f.low i.castSucc r ≤ f.level i.succ + (f.edge i.succ + B)/r) := by
    rcases low_split (f:=f) (i:=i) (r:=r) with h|h
    · exact .inl h
    rcases le_total r M with hrm|hmr
    · have hh := (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hrm hp).trans hm)
      right
      rw [add_div]
      constructor <;> linarith only [hh,h.1,h.2,ha,hb]
    · have hh := (div_le_iff₀ hr).mpr
        (he.trans (mul_le_mul_of_nonneg_left hmr (sub_nonneg.mpr hd)))
      rw [add_div] at hh
      exact .inl (le_trans h.2 ((by linarith only [hh] :
        f.curve.level i.succ + f.edge i.succ / r ≤ f.level i.castSucc - f.rank i.castSucc / r).trans
        (le_max_right ..)))
  constructor
  · intro r hr
    rcases aux r hr with h|h
    · exact h.trans (max_le (add_nonneg hu (div_nonneg hB hr.le))
        ((sub_le_self _ (div_nonneg (hf.rank_pos _).le hr.le)).trans
          (le_add_of_nonneg_right (div_nonneg hB hr.le))))
    exact h.1
  intro r hr
  rcases aux r hr with h|h
  · exact le_max_of_le_left h
  exact le_max_of_le_right h.2

end Ledger.Flight
end ErdosWoods.Comparison.Orders.Cascade
