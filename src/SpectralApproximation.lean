import SpectralEntry
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Simultaneous approximation of the two triangular parameters

Each local target is in the closure of the embedded field, since
this closure contains the reals and is stable under conjugation.
Weak approximation then gives one pair for all infinite places.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix Finset
open scoped ComplexConjugate
variable {E : Type} [Field E] {A : Pairing E} {x : E}

open NumberField Filter Topology
namespace Approx
variable (σ : E →+* ℂ)

def closed := σ.fieldRange.topologicalClosure

theorem element (x : E) : σ x ∈ closed σ :=
  subset_closure (s:=Set.range σ) (Set.mem_range_self x)

theorem real (x : ℝ) : (x:ℂ) ∈ closed σ := by
  apply Rat.denseRange_cast.induction_on (p:=fun x : ℝ => (x:ℂ) ∈ closed σ) x
  · exact (isClosed_closure (s:=Set.range σ)).preimage Complex.continuous_ofReal
  · intro q
    simp

theorem conjugate (x : E) : conj (σ x) ∈ closed σ := by
  have hh := (closed σ).sub_mem (real σ (2*(σ x).re)) (element σ x)
  rwa [← Complex.add_conj,add_sub_cancel_left] at hh

theorem local_pair (A : Pairing E) :
    ((root (A.map σ):ℂ),shift (A.map σ)) ∈ closure (Set.range (Prod.map σ σ)) := by
  rw [Set.range_prodMap,closure_prod_eq]
  refine ⟨real σ _,?_⟩
  have hd : (A.map σ).det ∈ closed σ := by
    rw [← σ.mapMatrix_apply,← σ.map_det]
    exact element _ _
  have hp : ((A.map σ) * (A.map σ)ᴴ) 1 0 ∈ closed σ := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact (closed σ).add_mem ((closed σ).mul_mem (element _ _) (conjugate _ _))
      ((closed σ).mul_mem (element _ _) (conjugate _ _))
  exact (closed σ).mul_mem ((closed σ).div_mem (real _ _) hd)
    ((closed σ).neg_mem ((closed σ).div_mem hp (real _ _)))

variable [NumberField E]

theorem place_continuous (v : InfinitePlace E) :
    Continuous (fun x : WithAbs v.1 => v.embedding x.ofAbs) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,InfinitePlace.norm_embedding_eq,WithAbs.norm_eq_apply_ofAbs]
  rfl

theorem simultaneously (A : Pairing E)
    (U : InfinitePlace E → Set (ℂ × ℂ))
    (h : ∀ v, ((root (A.map v.embedding):ℂ),shift (A.map v.embedding)) ∈ interior (U v)) :
    ∃ x y : E, ∀ v : InfinitePlace E, (v.embedding x,v.embedding y) ∈ U v := by
  let T := (v : InfinitePlace E) → WithAbs v.1
  let L (v : InfinitePlace E) (x : T × T) :=
    (v.embedding (x.1 v).ofAbs,v.embedding (x.2 v).ofAbs)
  have hu : IsOpen (⋂ v, L v ⁻¹' interior (U v)) := by
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_interior.preimage
      (((place_continuous v).comp ((continuous_apply v).comp continuous_fst)).prodMk
        ((place_continuous v).comp ((continuous_apply v).comp continuous_snd)))
  have hp (v : InfinitePlace E) : ∃ p : E × E,
      (v.embedding p.1,v.embedding p.2) ∈ interior (U v) := by
    obtain ⟨_,hm,⟨p,rfl⟩⟩ := mem_closure_iff_nhds.mp (local_pair v.embedding A)
      _ (isOpen_interior.mem_nhds (h v))
    exact ⟨p,hm⟩
  choose p hP using hp
  have he : (⋂ v, L v ⁻¹' interior (U v)).Nonempty :=
    ⟨(fun v => WithAbs.toAbs _ (p v).1,fun v => WithAbs.toAbs _ (p v).2),
      Set.mem_iInter.mpr hP⟩
  have hh := InfinitePlace.denseRange_algebraMap_pi E
  obtain ⟨⟨x,y⟩,hxy⟩ := (hh.prodMap hh).exists_mem_open hu he
  exact ⟨x,y,fun v => interior_subset (Set.mem_iInter.mp hxy v)⟩

#print axioms simultaneously
end Approx
end ErdosWoods.Comparison.Orders.Symmetric
