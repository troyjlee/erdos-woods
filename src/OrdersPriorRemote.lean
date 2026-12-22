import OrdersPriorDepth
import OrdersWavesChosen

/-! # Remote schedules have sufficiently small weighted depth -/
set_option autoImplicit false
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical BigOperators
open Tiling Palette Instructions Archive Radicals
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {G l : ℕ} {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {w₀ : Size} {F₀ : Discount.Layout w₀}
   {A : Pattern K s k F₀.Piece} {S : Setup K D s m B ε}

namespace Program
variable (P : Program S F₀.mesh A G l)

theorem issue_bound :
    issueSize (n:=G) (c:=G^2) P.V (slack G) ≤ (G:ℝ)^9 := by
  have h₀ := P.strong
  have ht : slack G ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ P.one)).trans (by norm_num)
  have h₁ := P.tile.small (Fin.last k)
  have h₂ : P.V.clock.level (Fin.last k) + 2*slack G + 1 ≤ (G:ℝ)^2 := by nlinarith only [ht,h₁,h₀]
  refine (size_bound P.V).trans ?_
  have hC := P.count
  calc
    _ ≤ Fintype.card (P.V.Index G (G^2))*(G:ℝ)^2 := by gcongr
    _ ≤ (G:ℝ)^7*(G:ℝ)^2 := by gcongr
    _ = _ := (pow_add (G:ℝ) 7 2).symm

variable {P} {h C θ g : ℝ} {m' : ℕ} {hm : 0 < m'} {p : Fin G} {b : Fin (G^2)}
    {Z : P.V.Display G (G^2) G g}

theorem remote_bound (ha : Instructions.Available p b P.V P.eps Z h C θ hm)
    (hc : 0 ≤ C) (hC : C ≤ G) :
    (∑ v ∈ pool K (openPlaces p b P.V P.eps Z),
        v.place.weight * (log v.resPrime.val / v.resPrime.val)) ≤ (G:ℝ)^10 := by
  refine ha.total.trans ?_
  calc
    _ ≤ (G:ℝ)^9 * C := mul_le_mul_of_nonneg_right P.issue_bound hc
    _ ≤ (G:ℝ)^9 * G := by gcongr
    _ = _ := (pow_succ (G:ℝ) 9).symm

theorem prior_bound_normal (small remote : Finset (FinPlace K))
    (d : Disjoint small remote)
    (hs : (∑ v ∈ small, v.place.weight) ≤ G)
    (hr : (∑ v ∈ remote, v.place.weight * (log v.resPrime.val/v.resPrime.val)) ≤ (G:ℝ)^10)
    (hh : Active.halfPower s ≤ G) (hg : (12:ℝ) ≤ G) {w : ℝ} (hw : 0 ≤ w) :
    (∑ v ∈ small ∪ remote, v.place.weight * priorDepth s small remote G v) *
       (w * (2*(G:ℝ)^110)) ≤ w * (2/(G:ℝ)^70) := by
  refine le_trans (mul_le_mul_of_nonneg_right (priorDepth_sum d hs hr hh hg) (by positivity)) ?_
  have hG : (G:ℝ) ≠ 0 := by linarith
  exact (by field_simp : _ = _).le

#print axioms remote_bound
#print axioms prior_bound_normal
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
