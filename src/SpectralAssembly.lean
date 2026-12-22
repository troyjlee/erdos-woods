import SpectralSections

/-!
# Assembling independent sign pairs into one admissible gauge
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Finset Matrix Real OAI.NumberTheory.Beal
open scoped Classical Matrix ComplexConjugate
namespace Sections
variable {D G : Type} [Fintype D] [Fintype G] (q : D → G)

def restrict {α : Type} (f : D → α) (c : G) (i : Part q c) := f i.val

variable {B : D → Band} (g : ∀ c, Gauge (restrict q B c))

def assemble : Gauge B where
  G := join q fun c => (g c).G
  K := join q fun c => (g c).K
  L := join q fun c => (g c).L
  U := join q fun c => (g c).U
  herm := by simp only [transpose_join,Gauge.herm]
  symm := by simp only [transpose_join,Gauge.symm]
  posL i := by
    rw [entry q _ (c:=q i) ⟨i,rfl⟩ ⟨i,rfl⟩]
    exact (g _).posL _
  posU i := by
    rw [entry q _ (c:=q i) ⟨i,rfl⟩ ⟨i,rfl⟩]
    exact (g _).posU _
  triangularL i j h := by
    have he : q i = q j := by_contra (fun e => h (off q _ e))
    let v : Part q (q i) := ⟨i,rfl⟩
    let w : Part q (q i) := ⟨j,he.symm⟩
    have hh : (g (q i)).L v w ≠ 0 := by
      rw [←entry q (fun c => (g c).L) v w]
      exact h
    exact ((g _).triangularL v w hh).imp_left (congrArg Subtype.val)
  triangularU i j h := by
    have he : q i = q j := by_contra (fun e => h (off q _ e))
    let v : Part q (q i) := ⟨i,rfl⟩
    let w : Part q (q i) := ⟨j,he.symm⟩
    have hh : (g (q i)).U v w ≠ 0 := by
      rw [←entry q (fun c => (g c).U) v w]
      exact h
    exact ((g _).triangularU v w hh).imp_left (congrArg Subtype.val)
  unit := by
    simp only [transpose_join,product,Gauge.unit]
    refine Eq.trans ?_ (identity q)
    refine congrArg (join q) (funext fun c => ?_)
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  schur := by simp only [transpose_join,product,Gauge.schur,difference]

theorem factor :
    (assemble q g).factor = ∑ c, (g c).factor := by
  rw [Gauge.factor,sum_all q]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
  simp only [assemble,entry,restrict]

theorem price :
    Axis.price B (assemble q g) = ∑ c, Axis.price (restrict q B c) (g c) := by
  simp only [Axis.price,factor,sum_sub_distrib]
  rw [sum_all q]
  rfl

theorem trace :
    (∑ i, (assemble q g).G i i) = ∑ c, ∑ i, (g c).G i i := by
  rw [sum_all q]
  exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => entry q (fun c => (g c).G) i i

theorem value (z : D → ℂ) :
    (assemble q g).value z = ∑ c, (g c).value (restrict q z c) := by
  rw [Gauge.value,sum_all q]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
  rw [sum_all q,sum_eq_single_of_mem c (mem_univ _)]
  · exact sum_congr rfl fun j _ => by simp only [assemble,entry,restrict]
  intro d _ hd
  refine sum_eq_zero fun j _ => ?_
  have hn : q i.val ≠ q j.val := by rw [i.property,j.property]; exact hd.symm
  simp only [assemble,off q _ hn,zero_mul,sub_zero]

#print axioms value
end Sections
end ErdosWoods.Comparison.Orders.Cascade
