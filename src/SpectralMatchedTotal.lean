import SpectralLayerTotal
import SpectralOppositeResidues

/-!
# Total matched jet and residue savings at a candidate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

variable {A : Type} [Fintype A] (q : A → R → ℕ) (f : A → R ≃ R)
  (B : A → Matrix R R (𝓞 E)) (h : R → ℝ) (H ε G : ℝ)

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Width
variable {M S q f B h H ε G} {Q : R → ℕ}
  {N : ℕ} (P : Auxiliary.Pool R N) (c : Fin (N^2))

namespace Opposite
variable (d : Opposite M S q f B h H ε G Q) (w : A → ℝ)

def jetGain (x : A) (a : ℕ) (i : R) :=
  gain h (promote h H (layerSet (q x) (f x) a)) (d.jet x a).p i

def jetTotal (m : ℕ) := ∑ x, w x * ∑ a ∈ range m, ∑ i, d.jetGain x (a+1) i

omit [NumberField E] in
theorem jets (hw : ∀ x, 0 ≤ w x) {m : ℕ} (hm : ∀ x j, q x j ≤ m) :
    credits (load q f w) h H / 2 ≤ d.jetTotal w m := by
  rw [←slot_total q f w h H hm,sum_div]
  refine sum_le_sum fun x _ => ?_
  rw [mul_div_assoc,sum_div]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => (d.jet x (a+1)).rebate) (hw x)

variable (D : Opposite M S q f B h H ε G (fun j => (P.Q (c,j)).val)) (hh : Antitone h)

def resGain (j : R) (u : (P.factors E (c,j)).ι) (i : R) :=
  gain h (promote h H {j}) (D.reductions P c hh j u).p i

def resTotal := ∑ j, ∑ u : (P.factors E (c,j)).ι,
  log (Fintype.card (Res (P.atPlace E ⟨(c,j),u⟩))) * ∑ i, D.resGain P c hh j u i

omit [Fintype A] in
theorem residues (hg : (discr E).natAbs ≤ N) :
    credits (fun j => Module.finrank ℚ E * log (P.Q (c,j)).val) h H / 2 ≤ D.resTotal P c hh := by
  rw [credits,sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [← P.total_length E hg (c,j),Finset.mul_sum,sum_div]
  refine sum_le_sum fun u _ => ?_
  rw [mul_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (D.reductions P c hh j u).rebate
    (log_nonneg (by exact_mod_cast (Fintype.one_lt_card (α:=Res (P.atPlace E ⟨(c,j),u⟩))).le))

#print axioms jets
#print axioms residues

end Opposite

end ErdosWoods.Comparison.Orders.Metric
