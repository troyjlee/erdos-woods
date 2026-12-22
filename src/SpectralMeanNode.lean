import SpectralMeanMoment

/-!
# A common error estimate for long packets with a shrinking log enlargement
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cascade
open scoped ComplexConjugate Classical Topology BigOperators
variable {E : Type} [Field E] [NumberField E] {t : ℚ}
    (r : Radicals t E)
variable {D : Type} {g : D → Gal(E/ℚ)} {B : D → Band}
variable [Fintype D]
local notation "ΣE" => E →+* ℂ
namespace Readings
variable (a : Readings g B)
open Filter

def adjustment (e t w : ℝ) :=
  a.meanShift e + t * dslope (Gauge.wide B) 0 e + w * a.diagonal / 2

theorem shift_cont : Continuous a.meanShift := by
  unfold meanShift
  simp only [expect_eq_sum_div_card,Gauge.shift]
  fun_prop

theorem adjustment_limit {ι : Type*} {l : Filter ι} {e t w : ι → ℝ}
    (he : Tendsto e l (𝓝 0)) (ht : Tendsto t l (𝓝 0)) (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun i => a.adjustment (e i) (t i) (w i)) l (𝓝 (a.meanShift 0)) := by
  have h := ((a.shift_cont.tendsto 0 |>.comp he).add
    (ht.mul ((Gauge.wide_slope (B:=B)).tendsto.comp he))).add ((hw.mul_const a.diagonal).div_const 2)
  simpa only [adjustment,Function.comp_def,zero_mul,zero_div,add_zero] using h

def surcharge (e Y : ℝ) := a.adjustment e (e*Y) (exp (-2*Y))

theorem surcharge_limit {ι : Type*} {l : Filter ι} {e Y : ι → ℝ}
    (he : Tendsto e l (𝓝 0)) (ht : Tendsto (fun i => e i * Y i) l (𝓝 0))
    (hy : Tendsto Y l atTop) :
    Tendsto (fun i => a.surcharge (e i) (Y i)) l (𝓝 (a.meanShift 0)) := by
  exact a.adjustment_limit he ht (Real.tendsto_exp_atBot.comp
    (hy.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0)))

variable {e Y : ℝ} (he : 0 ≤ e)
variable {X : Type} [Fintype X] (x : X → E)

def meanNode (Y : ℝ) :=
  𝔼 σ : ΣE, (((a.gauge σ).padded e he).rescale Y).node (fun u => evaluated σ g (x u))

theorem mean_node :
    a.meanNode he x Y =
      exp (-2*Y) * Axis.total B * energy x / 2 + Axis.total B * Y + a.surcharge e Y := by
  simp only [meanNode,Gauge.padded_node,expect_add_distrib,expect_const univ_nonempty]
  rw [←mul_expect,a.mean_moment]
  unfold surcharge adjustment meanShift
  ring

#print axioms mean_node
#print axioms surcharge_limit
end Readings

end ErdosWoods.Comparison.Orders.Radicals
