import SpectralAdmissible

/-!
# One algebraic pair for every embedding with explicit error
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {x : E}

open NumberField

structure Tuning (n : ℕ) (A : Pairing E) where
  x : E
  y : E
  nz : x ≠ 0
  moderate : ∀ σ : E →+* ℂ, Moderate n ((rotate A x y).map σ)
  reverse : ∀ σ : E →+* ℂ, Moderate n ((back (rotate A x y)).map σ)
  log : ∀ σ : E →+* ℂ, |Real.log ‖σ x‖ - Real.log (root (A.map σ))| < 1 / (n+1:ℝ)

namespace Approx

theorem norms (σ : E →+* ℂ) (x : E) :
    ‖(InfinitePlace.mk σ).embedding x‖ = ‖σ x‖ := InfinitePlace.norm_embedding_eq _ _

theorem roots (σ : E →+* ℂ) (A : Pairing E) :
    root (A.map (InfinitePlace.mk σ).embedding) = root (A.map σ) := by
  simp only [root,firstSq,Matrix.map_apply,norms]

theorem transport (σ : E →+* ℂ) (A : Pairing E) {n : ℕ}
    (h : Moderate n (A.map (InfinitePlace.mk σ).embedding)) : Moderate n (A.map σ) := by
  intro i j
  simpa only [← rho_map,Matrix.map_apply,norms] using h i j

variable [NumberField E]

theorem exists_tuning (n : ℕ) (hd : A.det ≠ 0) : Nonempty (Tuning n A) := by
  have he (v : InfinitePlace E) : (A.map v.embedding).det ≠ 0 := by
    rw [← v.embedding.mapMatrix_apply,← v.embedding.map_det]
    exact (map_ne_zero_iff _ v.embedding.injective).mpr hd
  obtain ⟨x,y,h⟩ := simultaneously A
    (fun v => {p | Admissible n (A.map v.embedding) p}) (fun v => admit (he v) _)
  have all (v : InfinitePlace E) : Admissible n (A.map v.embedding) (v.embedding x,v.embedding y) :=
    h v
  have hn : x ≠ 0 := by
    let v : InfinitePlace E := Classical.arbitrary _
    exact fun hx => (all v).1 (by simp [hx])
  refine ⟨x,y,hn,?_,?_,?_⟩
  · intro σ
    apply transport
    rw [rotate_map]
    exact (all _).2.1
  · intro σ
    apply transport
    rw [back_map,rotate_map]
    exact (all _).2.2.1
  · intro σ
    simpa only [norms,roots] using (all (InfinitePlace.mk σ)).2.2.2

#print axioms exists_tuning
end Approx
end ErdosWoods.Comparison.Orders.Symmetric
