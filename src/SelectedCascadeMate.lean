import SelectedCascadeInstalled
import SelectedCascadeScene
/-! Representing the conjugate letter simultaneously at conjugate embeddings. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Gauss PowerPrice Sensor ProbeCalculus Profile Filter Topology
namespace Carriers
open Jacobi.Trail Ledger

variable {K F X D J : Type} [Field K] [NumberField K] [Field F] [CharZero F]
  [IsAlgClosed F] {A : Env X} {N : ℕ} (P : Mux K A J D N) (e : K →+* F)
  {b : ℝ} {Δ : Finset D}


section
variable [IsGalois ℚ K]

private theorem conjugator (σ : K →+* ℂ) :
    ∃ f : Gal(K/ℚ), ∀ x, σ (f x) = conj (σ x) := by
  obtain ⟨f,h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) σ
    ((starRingEnd ℂ).comp σ) (Subsingleton.elim ..)
  exact ⟨f.symm,RingHom.congr_fun h⟩

def mirror (w : InfinitePlace K) := (conjugator w.embedding).choose

theorem mirror_at (σ : K →+* ℂ) (x : K) :
    σ (mirror (InfinitePlace.mk σ) x) = conj (σ x) := by
  generalize h : InfinitePlace.mk σ = w
  have hm : w.embedding (mirror w x) = conj (w.embedding x) :=
    (conjugator _).choose_spec x
  obtain hs | hs := InfinitePlace.mk_eq_iff.mp (w.mk_embedding.trans h.symm)
  · rw [← hs]; exact hm
  · rw [← hs]; simp only [ComplexEmbedding.conjugate_coe_eq,hm]
end


def tap (d : D) (j : Fin (N+1)) (x : P.Assign b) : F :=
  e (P.carrier true d j x.1) + Seed.value F (x.2 ⟨d,j,P.core d⟩)

def mate (f : Gal(K/ℚ)) (d : D) (j : Fin (N+1)) (x : P.Assign b) : F :=
  e (f (P.carrier true d j x.1)) + (Seed.value F (x.2 ⟨d,j,P.core d⟩))⁻¹

theorem mate_at [IsGalois ℚ K] (τ : F →+* ℂ) (d : D) (j) (x : P.Assign b) :
    τ (mate P e (mirror (InfinitePlace.mk (τ.comp e))) d j x) =
      conj (τ (tap P e d j x)) := by
  unfold tap mate
  rw [map_add,map_add,map_add,map_inv₀,Complex.inv_eq_conj
    (Seed.norm_embedding_value ..)]
  exact congrArg (· + _) (mirror_at (τ.comp e) _)

private theorem inverse_integral (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    (x : Seed b) : IsIntegral ℤ (Seed.value F x)⁻¹ := by
  obtain ⟨n,hn,h⟩ := (Seed.value_finOrder F x).exists_pow_eq_one
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he : (Seed.value F x)⁻¹ = Seed.value F x ^ m :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ',h])
  exact he.symm ▸ (Seed.value_integral F x).pow m

theorem mate_integral (f : Gal(K/ℚ)) (d : D) (j) (x : P.Assign b) :
    IsIntegral ℤ (mate P e f d j x) :=
  (((P.carrier true d j x.1).property.map f.toRingHom.toIntAlgHom).map
    e.toIntAlgHom).add (inverse_integral F _)

#print axioms mate_at
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
