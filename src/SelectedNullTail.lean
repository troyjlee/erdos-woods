import SelectedNullRepeat

/-!
# Exterior mass of a profile

A bound against every quadrature whose tail above z is at most 1/z.
The standard left-endpoint quadrature with weights 1/a-1/b has this
property on every finite collection of disjoint positive intervals.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



structure Test {ι : Type} [Fintype ι] (u w : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ u i
  nonneg : ∀ i, 0 ≤ w i
  tail : ∀ z : ℝ, 0 < z → (∑ i, if z ≤ u i then w i else 0) ≤ 1/z

structure Cheap (f : Law) (ε : ℝ) : Prop where
  sum : ∀ {ι : Type} [Fintype ι] (u w : ι → ℝ) (b : ι → Bool), Test u w →
    (∑ i, w i * f (b i) (u i)) ≤ ε

namespace Cheap

variable {f g : Law} {ε δ : ℝ}

theorem bound (h : Cheap f ε) (k : ε ≤ δ) : Cheap f δ := by
  constructor; intro ι _ u w b hu
  exact (h.sum u w b hu).trans k

theorem mono (h : Cheap f ε) (k : ∀ c x, 0 ≤ x → g c x ≤ f c x) : Cheap g ε := by
  constructor; intro ι _ u w b hu
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k _ _ (hu.pos i))
    (hu.nonneg i)).trans (h.sum u w b hu)

theorem zero : Cheap (fun _ _ => 0) 0 := by constructor; intro ι _ u w b hu;simp

theorem add (h : Cheap f ε) (k : Cheap g δ) :
    Cheap (fun c x => f c x + g c x) (ε + δ) := by
  constructor; intro ι _ u w b hu
  simpa only [mul_add,sum_add_distrib] using add_le_add (h.sum u w b hu) (k.sum u w b hu)

theorem times (h : Cheap f ε) {r : ℝ} (hr : 0 ≤ r) :
    Cheap (fun c x => r * f c x) (r*ε) := by
  constructor; intro ι _ u w b hu
  simpa only [mul_sum,mul_left_comm r] using mul_le_mul_of_nonneg_left (h.sum u w b hu) hr

theorem cut {x : ℝ} (hx : 0 < x) : Cheap (fun _ u => if x ≤ u then 1 else 0) (1/x) := by
  constructor; intro ι _ u w b hu
  simpa only [mul_ite,mul_one,mul_zero] using! hu.tail x hx

theorem by_rank {a : ℝ} (ha : 0 < a)
    (below : ∀ c x, 0 ≤ x → a*x < 1 → f c x ≤ 0)
    (bit : ∀ c x, 0 ≤ x → f c x ≤ 1) : Cheap f a := by
  refine bound (ε:=1/(1/a)) (mono (f:=fun _ u => if 1/a ≤ u then 1 else 0)
    (cut (one_div_pos.mpr ha)) ?_) (by simp)
  intro c x hx
  split
  · exact bit c x hx
  next he =>
    exact below c x hx (by rw [mul_comm];exact (lt_div_iff₀ ha).mp (lt_of_not_ge he))

theorem total {ι : Type} [Fintype ι] {f : ι → Law} {ε : ι → ℝ} (h : ∀ i, Cheap (f i) (ε i)) :
    Cheap (fun c x => ∑ i, f i c x) (∑ i, ε i) := by
  constructor; intro κ _ u w b hu
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => (h i).sum u w b hu

end Cheap

end ErdosWoods.Comparison.Orders.Null
