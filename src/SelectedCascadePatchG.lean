import SelectedCascadeSpreadSum
/-! The gate installed on a finite family of disjoint sites. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Matrix Jacobi Jacobi.Trail
namespace Gauge

variable {D I : Type} {Y : I → Type}
  [Fintype D] [Fintype I] [∀ i, Fintype (Y i)]
  (e : (Σ i, Y i) ≃ D) {b : D → Band}


variable (G : ∀ i, Gauge (fun x : Y i => b (e ⟨i,x⟩)))

def patch : Gauge b where
  G := spread e (fun i => (G i).G)
  K := spread e (fun i => (G i).K)
  L := spread e (fun i => (G i).L)
  U := spread e (fun i => (G i).U)
  herm := by simp only [spread_transpose, Gauge.herm]
  symm := by simp only [spread_transpose, Gauge.symm]
  posL x := by
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective x
    rw [spread_here]
    exact (G i).posL x
  posU x := by
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective x
    rw [spread_here]
    exact (G i).posU x
  triangularL := by
    apply spread_relation
    intro i x y h
    exact ((G i).triangularL x y h).imp_left fun he => by rw [he]
  triangularU := by
    apply spread_relation
    intro i x y h
    exact ((G i).triangularU x y h).imp_left fun he => by rw [he]
  unit := by simp only [spread_transpose,spread_mul,Gauge.unit,spread_one]
  schur := by
    simp only [spread_transpose,spread_mul,spread_sub]
    exact congrArg (spread e) (funext fun i => (G i).schur)

omit [Fintype I] [∀ i, Fintype (Y i)] in
theorem spread_along {Ω : Type} {f : D → Ω}
    (h : ∀ i x y, f (e ⟨i,x⟩) = f (e ⟨i,y⟩))
    (M : ∀ i, Matrix (Y i) (Y i) ℝ) :
    Along f (matC (spread e M)) := by
  intro x y hh
  have ht : spread e M x y ≠ 0 := by
    contrapose! hh
    simp [matC,hh]
  exact spread_relation e M (R:=fun a b => f a = f b) (fun i x y _ => h i x y) x y ht

theorem patch_graded {Ω : Type} {f : D → Ω}
    (h : ∀ i x y, f (e ⟨i,x⟩) = f (e ⟨i,y⟩)) : Graded f (setup (patch e G)) :=
  ⟨spread_along e h (fun i => (G i).L), spread_along e h (fun i => (G i).U),
    spread_along e h (fun i => (G i).K)⟩

#print axioms patch
end Gauge
end ErdosWoods.Comparison.Orders.Cascade
