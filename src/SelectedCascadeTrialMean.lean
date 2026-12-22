import SelectedCascadeDiagonal
/-! The marked price on pages, with its two exact finite-seed corrections. -/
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

variable {P e} {v : FinPlace K} {n : ℕ}
open MvPolynomial
namespace Bank
variable (A₀ : Bank P Δ v) (e : K →+* F) {R R' : Type} [CommRing R] [CommRing R']
  (u : Gal(K/ℚ)) (f : F →+* R) (z : Port P n → R)

variable [Finite X] [Nonempty X] [Fintype J] [Fintype D]
  (τ : F →+* ℂ) (w : Port P n → ℂ) {α : ℝ}
open Hermite


def clean (P : Mux K A J D N) (Δ : Finset D) (σ : K →+* ℂ)
    (x : J → X) (i : Point Δ N) := σ (P.carrier true i.1 i.2 x)

def inject (P : Mux K A J D N) (i : Point Δ N) : P.Noise :=
  ⟨i.1,i.2,P.core i.1⟩

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] [Fintype D] in
theorem injective : Function.Injective (inject P (Δ:=Δ)) := by
  rintro ⟨⟨d,h⟩,i⟩ ⟨⟨b,g⟩,j⟩ he
  have h₁ : d = b := congrArg Sigma.fst he
  subst b
  simpa [inject] using he

omit [NumberField K] [Nonempty X] in
theorem sample (g : Sheet (board P Δ) N) (n : ℕ) :
    (𝔼 x : P.Assign n, g.toGauge.value (srcs e τ Δ x)) / 2 =
      Noise.adjusted g.toGauge (clean P Δ (τ.comp e)) n := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (Seed (n:ℝ))
  let inst := instFintypeProd (J → X) (P.Noise → Seed (n:ℝ))
  rw [Subsingleton.elim (assignment P (n:ℝ)) (show Fintype (P.Assign n) from inst)]
  change (𝔼 x : (J → X) × (P.Noise → Seed (n:ℝ)), g.toGauge.value (srcs e τ Δ x)) / 2 = _
  unfold Noise.adjusted
  rw [Subsingleton.elim (Fintype.ofFinite (J → X)) (inferInstance : Fintype (J → X))]
  congr 1
  rw [←univ_product_univ,expect_product]
  apply expect_congr rfl
  intro x _
  refine Eq.trans ?_ (Noise.average τ n _ _ (injective (P:=P) (Δ:=Δ)) _)
  apply expect_congr rfl
  intro u _
  congr 1
  funext i
  simp [srcs,tap,Noise.select,clean,inject]


def FitsInput (P : Mux K A J D N) (Δ : Finset D) (M : ℝ) : Prop :=
  ∀ σ x i, ‖clean P Δ σ x i‖ + 1 ≤ M

omit [Nonempty X] in
theorem uniform (P : Mux K A J D N) (Δ : Finset D) : ∃ M, FitsInput P Δ M := by
  obtain ⟨M,hM⟩ := (Set.finite_range
    (fun a : (K →+* ℂ) × (J → X) × Point Δ N => ‖clean P Δ a.1 a.2.1 a.2.2‖ + 1)).bddAbove
  exact ⟨M,fun σ x i => hM ⟨(σ,x,i),rfl⟩⟩

omit [NumberField K] [Finite X] [Fintype J] [Fintype D] [Nonempty X] in
theorem fits {M : ℝ} (hm : FitsInput P Δ M) (x : P.Assign n) (i) :
    ‖srcs e τ Δ x i‖ ≤ M := by
  rw [srcs,tap,map_add]
  refine (norm_add_le ..).trans ?_
  rw [Seed.norm_embedding_value]
  exact hm (τ.comp e) x.1 i

#print axioms sample
end Bank
end Carriers
end ErdosWoods.Comparison.Orders.Cascade
