import SpectralGapShift
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Arbitrary accuracy when reciprocal intervals touch

Keep the interval list fixed and open small auxiliary gaps. The
logarithmic sum uses the original endpoints. For any prescribed accuracy
the resulting matrix and its trace are independent of all later scales.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix
open scoped Matrix
variable {D : Type} [LinearOrder D]

open OrderDual Filter Trace
open scoped Topology

namespace Intervals

structure Chain (D : Type) [LinearOrder D] where
  a : D → ℝ
  b : D → ℝ
  pos : ∀ i, a i < b i
  apart : ∀ {i j}, i < j → b i ≤ a j

namespace Chain
variable (C : Chain D) {t : ℝ}

theorem increasing : StrictMono C.a :=
  fun _ _ h => (C.pos _).trans_le (C.apart h)

def displacement (t : ℝ) (i : D) := t * C.a i

theorem ordered (ht : 0 < t) : StrictMono (C.displacement t) :=
  fun _ _ h => mul_lt_mul_of_pos_left (C.increasing h) ht

def space (ht : 0 < t) : Intervals D where
  a i := C.a i + C.displacement t i
  b i := C.b i + C.displacement t i
  pos i := add_lt_add_left (C.pos i) _
  apart h := add_lt_add_of_le_of_lt (C.apart h) (C.ordered ht h)

variable [Fintype D]

def target := -(∑ i, ∑ j, kernel (C.a i) (C.b i) (C.a j) (C.b j)) / 4

def atGap (t : ℝ) := -(∑ i, ∑ j, kernel
  (C.a i + C.displacement t i) (C.b i + C.displacement t i)
  (C.a j + C.displacement t j) (C.b j + C.displacement t j)) / 4

theorem limit : Tendsto C.atGap (𝓝[>] 0) (𝓝 C.target) := by
  have hc : Continuous C.atGap := by
    unfold atGap kernel rect displacement entropy
    fun_prop
  have h0 : C.atGap 0 = C.target := by simp [atGap,target,displacement]
  rw [←h0]
  exact hc.continuousWithinAt

def original (J : Intervals D) :=
  ∑ i, (C.b i * log (J.T i i) - C.a i * log (J.reflect.T (toDual i) (toDual i)))

theorem compare (ht : 0 < t) : C.atGap t ≤ C.original (C.space ht) := by
  have e : C.atGap t = ∑ i, (C.space ht).payment i := (C.space ht).sum_payment.symm
  rw [e]
  refine ((C.space ht).slide (C.ordered ht).monotone).trans (le_of_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  simp only [space,add_sub_cancel_right]

theorem choose {ε : ℝ} (he : 0 < ε) :
    ∃ J : Intervals D, (∀ i, J.mass i = C.b i - C.a i) ∧ C.target - ε ≤ C.original J := by
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and
    (C.limit.eventually (lt_mem_nhds (sub_lt_self C.target he)))).exists
  refine ⟨C.space ht,fun i => ?_,h.le.trans (C.compare ht)⟩
  simp only [mass,space,add_sub_add_right_eq_sub]

#print axioms choose
end Chain
end Intervals
end ErdosWoods.Comparison.Orders.Cascade
