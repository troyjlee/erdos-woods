import SpectralUniformLogs
import SpectralOppositeBudget
import OrdersFace

/-!
# A pure factor with specified marked pivots
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Direct
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal ErdosWoods.Comparison.Orders.Tree Tree.Tiling Tree.Tiling.Palette
open Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
    (M : Matrix R R (𝓞 K)) (S : R → ℝ) (h : R → ℝ)
    {ι : Type} [Fintype ι] {s : Shape} {k : ℕ} {P : Nat.Primes}
    {Z : Mesh ι} {C : Pattern K s k ι} {sym : R → Fin (k+1)}
    {cost : R → ℝ} {G H : ℝ}
    (f : ι → Gal(K/ℚ) → R ≃ R)

def counts (C : Pattern K s k ι) (sym : R → Fin (k+1)) (a : ι) (l : Gal(K/ℚ)) (i : R) :=
  multiplicity C sym a l (f a l i)

variable (hm : M.det = 1) (hs : ∀ i, 0 < S i)
  (hM : Short M (exp (G^4))) (hS : ∀ i, |log (S i)| ≤ G)
  (hg : 1 ≤ G) (hi : Fintype.card R ≤ G)
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H)
  (hc : column Z C sym cost = fun i => log (S i))
  (hw : ∀ a l, Tensor.Witness P M earlier (multiplicity C sym a l) (counts f C sym a l))

def face : Face Z C P sym cost H (4*G^5) where
  op := M
  reversible := ⟨_,Matrix.nonsing_inv_mul _ (by rw [hm];exact isUnit_one)⟩
  pred := earlier
  prior := by
    refine ⟨fun i => (earlier i).card,fun i j hij => card_lt_card ⟨?_,?_⟩⟩
    · intro k hk
      exact mem_earlier.mpr ((mem_earlier.mp hk).trans (mem_earlier.mp hij))
    · intro he
      exact lt_irrefl _ (mem_earlier.mp (he hij))
  credit := counts f C sym
  matched a l := ⟨f a l,fun _ => rfl⟩
  pivots := hw
  logs i σ := gs (weighted M S σ) earlier i
  predicts := by
    rw [hc]
    intro i σ
    simp only [exp_log (hs _)]
    exact prediction _ _ _ earlier i
  volume σ := by
    rw [hc]
    exact weighted_sum _ _ _ hm hs
  bounded i σ := uniform_log M S σ hm hs hM hS hg hi i
  depth := h
  valid := hr
  ordered _ _ hj := hh (mem_earlier.mp hj).le

theorem face_forward (b : ℝ) :
    let F := face M S h f hm hs hM hS hg hi hh hr hc hw
    (∑ i, F.depth i * (b + F.profit i)) =
      forward (Opposite.logs M S) (mass Z (counts f C sym)) h b := by
  intro F
  refine sum_congr rfl fun i _ => ?_
  rw [add_sub_assoc]
  rfl

#print axioms face_forward

end ErdosWoods.Comparison.Orders.Metric.Direct
