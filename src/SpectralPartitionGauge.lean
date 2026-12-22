import SpectralAssembly

/-!
# Simultaneous gauges for an arbitrary partition into conjugate pairs
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Finset Matrix Real OAI.NumberTheory.Beal
open scoped Classical Matrix ComplexConjugate
namespace Sections
variable {D G : Type} [Fintype D] [Fintype G] (q : D → G)

variable (u : D → Bool) (B : D → Band)

def Apart :=
  ∀ i j, q i = q j → u i = u j → ∀ t : ℝ, t ∈ B i → t ∈ B j → i = j

def kernel (i j : D) := if q i = q j then Axis.pair u B i j else 0

def gamma := ∑ i, ∑ j, kernel q u B i j

omit [Fintype D] [Fintype G] in
theorem within_pair (h : Apart q u B) (c : G) :
    Axis.Apart (restrict q u c) (restrict q B c) :=
  fun i j e t hi hj => Subtype.ext (h i j (i.property.trans j.property.symm) e t hi hj)

theorem groups :
    gamma q u B = ∑ c, Axis.gamma (restrict q u c) (restrict q B c) := by
  rw [gamma,sum_all q]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
  rw [sum_all q,sum_eq_single_of_mem c (mem_univ _)]
  · refine sum_congr rfl fun j _ => ?_
    rw [kernel,ite_eq_left (i.property.trans j.property.symm)]
    rfl
  · intro d _ he
    refine sum_eq_zero fun j _ => ?_
    rw [kernel,ite_eq_right (fun h => he (j.property.symm.trans (h.symm.trans i.property)))]

def tracked (w : G → ℂ) (i : D) := Axis.signal u (w (q i)) i

def Accurate (g : Gauge B) (ε : ℝ) : Prop :=
  Axis.price B g ≤ gamma q u B + Axis.total B * log (2*π)/2 + ε ∧
    ∀ w, g.value (tracked q u w) = ∑ i, (B i).width * ‖w (q i)‖^2

theorem choose (h : Apart q u B) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Gauge B, Accurate q u B g ε := by
  let e := ε / ((Fintype.card G : ℝ) + 1)
  have h₁ : 0 < e := by unfold e; positivity
  choose g price₀ val using (fun c => Axis.fixed (within_pair q u B h c) h₁)
  refine ⟨assemble q g,?_,fun w => ?_⟩
  · rw [price,groups]
    refine (sum_le_sum fun c _ => price₀ c).trans ?_
    have ht : (∑ c, Axis.total (restrict q B c)) = Axis.total B := (sum_all q (fun i => (B i).width)).symm
    have hc : (Fintype.card G:ℝ) * e ≤ ε := by
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₁.le).trans ?_
      exact le_of_eq (mul_div_cancel₀ _ (by positivity))
    rw [sum_add_distrib,sum_add_distrib,←sum_div,←sum_mul,ht,
      sum_const,card_univ,nsmul_eq_mul]
    exact add_le_add le_rfl hc
  · rw [value,sum_all q (fun i => (B i).width * ‖w (q i)‖^2)]
    refine sum_congr rfl fun c _ => ?_
    have eq : restrict q (tracked q u w) c = Axis.signal (restrict q u c) (w c) := by
      funext i
      by_cases hi : u i.val = true <;> simp [restrict,tracked,i.property,Axis.signal,hi]
    rw [eq,val,Axis.total,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [i.property]
    rfl

#print axioms choose
end Sections
end ErdosWoods.Comparison.Orders.Cascade
