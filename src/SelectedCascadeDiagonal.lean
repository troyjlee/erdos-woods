import SelectedCascadeBiasPair
/-! The two finite-seed corrections disappear in the large zoom limit. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Noise
open Filter Topology
open scoped Seed

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (τ : F →+* ℂ)


variable {D : Type} [Fintype D] {ω : D → Band} (g : Gauge ω)

theorem no_bias (x : D → ℂ) :
    weighted g x 0 0 = g.value x + ∑ i, g.G i i := by
  rw [weighted,Gauge.value,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq i (fun j => g.G i j)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : i=j
  · subst j
    simp [polar]
    ring
  · simp [polar,e]

theorem continuous (x : D → ℂ) :
    Continuous fun z : ℝ × ℝ => weighted g x z.1 z.2 := by
  unfold weighted
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases h : i = j <;> simp only [h,ite_true,ite_false,polar] <;> fun_prop

def adjusted {Y : Type} [Finite Y] (f : Y → D → ℂ) (n : ℕ) :=
  letI := Fintype.ofFinite Y
  (𝔼 x, weighted g (f x) (drift n 1) (drift n 2)) / 2

theorem limit {Y : Type} [Finite Y] [Nonempty Y] (f : Y → D → ℂ) :
    Tendsto (adjusted g f) atTop (𝓝 (g.moment f)) := by
  let _ := Fintype.ofFinite Y
  let v (n : ℕ) := (drift n 1,drift n 2)
  have hv : Tendsto v atTop (𝓝 (0,0)) := ((vanish (show 0 < 1 by decide)).prodMk_nhds (vanish (show 0 < 2 by decide))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h (x : Y) : Tendsto (fun n : ℕ => weighted g (f x) (drift n 1) (drift n 2))
      atTop (𝓝 (g.value (f x) + ∑ i, g.G i i)) := by
    rw [←no_bias]
    let h (z : ℝ × ℝ) := weighted g (f x) z.1 z.2
    change Tendsto (h ∘ v) atTop (𝓝 (h (0,0)))
    exact Tendsto.comp ((continuous g (f x)).tendsto (0,0)) hv
  have hh := (tendsto_finsetSum univ (fun x _ => h x)).div_const (#(univ : Finset Y) : ℝ)
  have he := hh.div_const 2
  simp only [← expect_eq_sum_div_card,expect_add_distrib,Fintype.expect_const] at he
  exact he

#print axioms limit
end Noise
end ErdosWoods.Comparison.Orders.Cascade
