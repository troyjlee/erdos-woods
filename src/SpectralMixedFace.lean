import SpectralMixedLoss
import SpectralUniformLogs
import OrdersFace

/-!
# An admissible mixed test at the selected position
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Mixed
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 K)) (S : R → ℝ) (D : ℝ) (h : R → ℝ) (H : ℝ)

open ErdosWoods.Comparison.Orders.Tree Tree.Tiling Tree.Tiling.Palette
variable {ι : Type} [Fintype ι] {s : Shape} {k : ℕ} {P : Nat.Primes}
  {Z : Mesh ι} {C : Pattern K s k ι} {sym : R ⊕ R → Fin (k+1)}
  {cost : R ⊕ R → ℝ} {G : ℝ}

variable (hm : M.det = 1) (hs : ∀ i, 1 ≤ S i)
  (hM : Short M (exp (G^4))) (hS : ∀ i, |log (S i)| ≤ G)
  (hD : |D| ≤ G) (hg : 1 ≤ G) (hi : Fintype.card (R ⊕ R) ≤ G)
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H) (hH : 0 ≤ H)
  (hc : column Z C sym cost = fun i => log (scales S D i))
  (hb : ∀ a l i, multiplicity C sym a l (Sum.inr i) = 0)

include hb in
omit [Fintype ι] [Fintype R] [LinearOrder R] in
theorem empty (a l) : multiplicity C sym a l =
    source (fun i => multiplicity C sym a l (Sum.inl i)) := by
  funext i
  cases i with
  | inl => rfl
  | inr i => exact hb a l i

omit [NumberField K] in
include hm hs hM hS hD hg hi in
theorem bounded_logs (i : R ⊕ R) (σ : K →+* ℂ) : |logs M S D i σ| ≤ 4*G^5 := by
  let := order R
  refine uniform_log _ _ σ (det_for M hm _) (positive S D hs)
    (bounded M (Real.one_le_exp (by positivity)) hM) ?_ hg hi i
  rintro (k|k)
  · exact hS k
  · simpa [scales] using hD

def face (P : Nat.Primes) : Face Z C P sym cost H (4*G^5) where
  op := extend M
  reversible := ⟨_,Matrix.nonsing_inv_mul _ (by rw [determinant M hm];exact isUnit_one)⟩
  pred := prior
  prior := priority
  credit a l := target (fun i => multiplicity C sym a l (Sum.inl i))
  matched a l := by
    rw [empty hb a l]
    exact matched _
  pivots a l := by
    rw [empty hb a l]
    exact witness _ hm _ _
  logs := logs M S D
  predicts := by
    rw [hc]
    intro i σ
    simp only [exp_log (positive S D hs _)]
    exact prediction _ _ _ prior i
  volume σ := by
    rw [hc]
    let := order R
    exact weighted_sum _ _ _ (det_for M hm _) (positive S D hs)
  bounded := bounded_logs M S D hm hs hM hS hD hg hi
  depth := depth h
  valid := Sum.rec (fun i => hr i) (fun _ => ⟨le_rfl,hH⟩)
  ordered := sorted h hh (fun i => (hr i).1)

theorem active_profit (i : R) :
    (face M S D h H hm hs hM hS hD hg hi hh hr hH hc hb P).profit (Sum.inl i) =
      ∑ σ, logs M S D (Sum.inl i) σ := by
  simp only [Face.profit,face,mass,target,Sum.elim_inl,Nat.cast_zero,mul_zero,
    sum_const_zero,sub_zero]

#print axioms active_profit

end ErdosWoods.Comparison.Orders.Metric.Mixed
