import SelectedCascadeIndependent
/-! Polarization with the actual one-symbol biases in each slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


namespace Noise
open Filter Topology
open scoped Seed

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (τ : F →+* ℂ)


def polar (x y : ℂ) (t : ℝ) (d : ℂ) := x*y + x*t + t*y + d

variable {I : Type} [DecidableEq I] [Fintype I] (b : ℝ) [Fintype (Seed b)]

theorem plain (x y : ℂ) (i j : I) :
    (𝔼 u, (x + select τ b i u) * (y + select τ b j u)) =
      polar x y (drift b 1) (if i=j then drift b 2 else (drift b 1:ℂ)^2) := by
  have h₁ (l : I) : (𝔼 u, select τ b l u) = drift b 1 :=
    (single l (fun a : Seed b => τ (Seed.value F a))).trans (first τ b)
  simp_rw [add_mul,mul_add,expect_add_distrib,Fintype.expect_const,←mul_expect,
    ←expect_mul,h₁,second]
  unfold polar
  ring

theorem starred (x y : ℂ) (i j : I) :
    (𝔼 u, conj (x + select τ b i u) * (y + select τ b j u)) =
      polar (conj x) y (drift b 1) (if i=j then 1 else (drift b 1:ℂ)^2) := by
  have h₁ : (𝔼 u, select τ b j u) = drift b 1 :=
    (single j (fun a : Seed b => τ (Seed.value F a))).trans (first τ b)
  have h₂ : (𝔼 u, conj (select τ b i u)) = drift b 1 :=
    (single i (fun a : Seed b => conj (τ (Seed.value F a)))).trans (first_conj τ b)

  simp_rw [map_add,add_mul,mul_add,expect_add_distrib,Fintype.expect_const,←mul_expect,
    ←expect_mul,h₁,h₂,adjoint]
  unfold polar
  ring

variable {D : Type} [Fintype D] {ω : D → Band} (g : Gauge ω)

def weighted (x : D → ℂ) (t u : ℝ) :=
  ∑ i, ∑ j,
    (g.G i j * (polar (conj (x i)) (x j) t (if i=j then 1 else (t:ℂ)^2)).re -
     g.K i j * (polar (x i) (x j) t (if i=j then u else (t:ℂ)^2)).re)

theorem average (f : D → I) (hf : Function.Injective f) (x : D → ℂ) :
    (𝔼 u, g.value (fun i => x i + select τ b (f i) u)) =
     weighted g x (drift b 1) (drift b 2) := by
  simp only [Gauge.value,weighted,expect_sum_comm,expect_sub_distrib,
    ←mul_expect,←Complex.re_expect,plain,starred,hf.eq_iff]

#print axioms average
end Noise
end ErdosWoods.Comparison.Orders.Cascade
