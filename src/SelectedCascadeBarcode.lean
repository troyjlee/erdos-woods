import SelectedCascadeBookkeep
/-! Using the cheaper real matrix data at each infinite place. -/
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

variable {K X D J : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
  [Fintype J] [Fintype D] {A : Env X} {N : ℕ} {P : Mux K A J D N} {Δ : Finset D}
  (σ : K →+* ℂ) (g : Sheet (board P Δ) N) {r κ : ℝ} (α : ℝ)


def invoice (S : (K →+* ℂ) → Sheet (board P Δ) N) :=
  (𝔼 σ, principal σ (S σ)) + ∑ d ∈ Δᶜ, basic P d

omit [NumberField K] [Fintype D] [Nonempty X] in
theorem conjugate {τ : K →+* ℂ} (h : InfinitePlace.mk σ = InfinitePlace.mk τ) :
    principal σ g = principal τ g := by
  rcases InfinitePlace.mk_eq_iff.mp h with h | h
  · rw [h]
  rw [←h]
  unfold principal Gauge.moment
  congr 3
  apply expect_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Bank.clean,ComplexEmbedding.conjugate_coe_eq,Complex.mul_re,Complex.conj_re,
    Complex.conj_im]
  ring

omit [Nonempty X] in
theorem cheaper (S : (K →+* ℂ) → Sheet (board P Δ) N) :
    ∃ U : InfinitePlace K → Sheet (board P Δ) N,
      invoice (fun σ => U (InfinitePlace.mk σ)) ≤ invoice S := by
  choose f _ hf using fun v : InfinitePlace K =>
    exists_min_image univ (fun σ => principal v.embedding (S σ)) univ_nonempty
  refine ⟨fun v => S (f v),add_le_add_left ?_ _⟩
  apply expect_le_expect
  intro σ _
  let v := InfinitePlace.mk σ
  rw [←conjugate v.embedding _ (τ:=σ) v.mk_embedding,←conjugate v.embedding (S σ) (τ:=σ)
    v.mk_embedding]
  exact hf _ _ (mem_univ _)

#print axioms cheaper
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
