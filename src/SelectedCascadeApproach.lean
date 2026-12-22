import SelectedCascadeRational
/-! Propagation depends continuously on the entries used at the finitely many times. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Trail
variable {N : ℕ}

variable {B : Board D} {R : Type} [CommRing R]

namespace Kit

open Filter Topology

structure Approaches (H : ℕ → Kit D N ℂ) (k : Kit D N ℂ) : Prop where
  up : ∀ i j, Tendsto (fun n => (H n).up i j) atTop (𝓝 (k.up i j))
  low : ∀ i j, Tendsto (fun n => (H n).low i j) atTop (𝓝 (k.low i j))
  fore : ∀ i j, Tendsto (fun n => (H n).fore i j) atTop (𝓝 (k.fore i j))
  back : ∀ i j, Tendsto (fun n => (H n).back i j) atTop (𝓝 (k.back i j))
  turn : ∀ i j, Tendsto (fun n => (H n).turn i j) atTop (𝓝 (k.turn i j))
  first : ∀ d e, Tendsto (fun n => (H n).first d e) atTop (𝓝 (k.first d e))
  scale : ∀ l, Tendsto (fun n => (H n).scale l) atTop (𝓝 (k.scale l))
  front : ∀ d, Tendsto (fun n => (H n).front d) atTop (𝓝 (k.front d))
  echo : ∀ t i j, Tendsto (fun n => (H n).echo t i j) atTop (𝓝 (k.echo t i j))
  all : ∀ i j, Tendsto (fun n => (H n).all i j) atTop (𝓝 (k.all i j))

namespace Approaches
variable {H : ℕ → Kit D N ℂ} {k : Kit D N ℂ} (g : Approaches H k)
  {w x y z : ℕ → Point D N → ℂ} {v a b u : Point D N → ℂ}
  {δ : ℕ → ℂ} {e : ℂ} (hw : Tendsto w atTop (𝓝 v)) (hδ : Tendsto δ atTop (𝓝 e))
  (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
  (hz : Tendsto z atTop (𝓝 u))

include g hw

omit [Fintype D] in
theorem mask (B : Board D) (t : ℝ) (l : Hop D N) :
    Tendsto (fun n => (H n).mask B (w n) t l) atTop (𝓝 (k.mask B v t l)) := by
  by_cases h : B.age (src l) = t
  · simp only [Kit.mask,h,↓reduceIte,wire]
    exact (g.scale l).mul (tendsto_pi_nhds.mp hw _)
  simp [Kit.mask,h]

include hx hy hz

theorem feed (B : Board D) (t l) :
    Tendsto (fun n => (H n).feed B (w n) (x n) (y n) (z n) t l) atTop
      (𝓝 (k.feed B v a b u t l)) := by
  simp only [Kit.feed,mulVec,dotProduct]
  exact ((tendsto_finsetSum _ fun j _ => (g.back _ j).mul (tendsto_pi_nhds.mp hy j)).sub
    (tendsto_finsetSum _ fun j _ => (g.fore _ j).mul (tendsto_pi_nhds.mp hx j))).sub
      (tendsto_finsetSum _ fun l _ => ((g.turn _ _).mul (g.mask hw B t l)).mul
        (tendsto_finsetSum _ fun j _ => (g.low _ j).mul (tendsto_pi_nhds.mp hz j)))

theorem reflect (B : Board D) (t i) :
    Tendsto (fun n => (H n).reflect B (w n) (x n) (y n) (z n) t i) atTop
      (𝓝 (k.reflect B v a b u t i)) := by
  simp only [Kit.reflect]
  exact tendsto_finsetSum _ fun l _ => ((g.echo t i _).mul (g.mask hw B t l)).mul
    (g.feed hw hx hy hz B t l)

include hδ

omit hx hy hz [Fintype D] in
theorem line (B : Board D) (i l j) :
    Tendsto (fun n => (H n).line B (w n) (δ n) i l j) atTop (𝓝 (k.line B v e i l j)) := by
  simp only [Kit.line]
  split
  · exact tendsto_pi_nhds.mp hw _
  exact hδ.mul (((g.up _ _).mul (g.mask hw B _ l)).mul (g.low _ j))

theorem advance (B : Board D) :
    Tendsto (fun n => (H n).advance B (w n) (δ n) (x n) (y n) (z n)) atTop
      (𝓝 (k.advance B v e a b u)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp only [Kit.advance]
  exact (tendsto_pi_nhds.mp hx i).add ((tendsto_finsetSum _ fun l _ =>
    tendsto_finsetSum _ fun j _ => (g.line hw hδ B i l j).mul (tendsto_pi_nhds.mp hz j)).add
    (tendsto_finsetSum _ fun l _ => (hδ.mul ((g.up _ _).mul (g.mask hw B _ l))).mul
      (g.reflect hw hx hy hz B _ _)))

omit hz in
theorem signal (B : Board D) :
    Tendsto (fun n => (H n).signal B (w n) (δ n) (x n) (y n)) atTop
      (𝓝 (k.signal B v e a b)) := by
  suffices ∀ m, Tendsto (fun n => (H n).run B (w n) (δ n) (x n) (y n) m) atTop
      (𝓝 (k.run B v e a b m)) from this _
  intro m
  induction m with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    simp only [run,Function.iterate_succ_apply']
    exact g.advance hw hδ hx hy ih B

end Approaches
#print axioms Approaches.signal
end Kit
end Trail
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
