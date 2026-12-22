import OrdersAllowance

/-!
# Simultaneous full-sector cascades

The matrix rule uses reciprocal endpoints before multiplication by
the thermal scale. The restrictions on L and U are strict off the
diagonal. Thus coincidences between different conjugate sides cause
no tied pivots within one side.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

structure Gauge {D : Type} [Fintype D] (band : D → Band) where
  G : Matrix D D ℝ
  K : Matrix D D ℝ
  L : Matrix D D ℝ
  U : Matrix D D ℝ
  herm : Gᵀ = G
  symm : Kᵀ = K
  posL : ∀ i, 0 < L i i
  posU : ∀ i, 0 < U i i
  triangularL : ∀ i j, L i j ≠ 0 → i = j ∨ (band j).lo < (band i).lo
  triangularU : ∀ i j, U i j ≠ 0 → i = j ∨ (band i).hi < (band j).hi
  unit : Uᵀ * G * U = 1
  schur : Lᵀ * L = G - K * (U * Uᵀ) * K

namespace Gauge
variable {D : Type} [Fintype D] {band : D → Band} (g : Gauge band)

def value (z : D → ℂ) : ℝ :=
  ∑ i, ∑ j, (g.G i j * (conj (z i) * z j).re - g.K i j * (z i * z j).re)

def moment {X : Type} [Finite X] (z : X → D → ℂ) : ℝ :=
  letI := Fintype.ofFinite X
  ((𝔼 x, g.value (z x)) + ∑ i, g.G i i) / 2

def factor : ℝ :=
  ∑ i, ((band i).lo⁻¹ * log (g.L i i) + (band i).hi⁻¹ * log (g.U i i))

def node {X : Type} [Finite X] (z : X → D → ℂ) : ℝ :=
  g.moment z +
    (∑ i, ((band i).lo⁻¹ * (log (band i).lo⁻¹ - eulerMascheroniConstant) -
      (band i).hi⁻¹ * (log (band i).hi⁻¹ - eulerMascheroniConstant))) / 2 - g.factor
end Gauge

structure Block (K : Type) [Field K] {X : Type} (A : Env X) where
  D : Type
  [inst : Fintype D]
  I : Sector
  x : D → X → 𝓞 K
  typed : ∀ i, A.Typed I (x i)
  band : D → Band
  top : D → ℝ
  gauge : (K →+* ℂ) → Gauge band

attribute [instance] Block.inst

namespace Block
variable {K : Type} [Field K] {X : Type} {A : Env X} (B : Block K A)

def test [NumberField K] {κ : ℝ} (hk : 0 < κ) : Test K A :=
  ∑ i, Test.win (Win.marker B.I (B.x i) (B.typed i)) ((B.band i).scale κ hk) (B.top i)

def arch (σ : K →+* ℂ) (x : X) (i : B.D) := σ (B.x i x : K)

def fee [NumberField K] [Finite X] :=
  B.I.mass * (𝔼 σ : K →+* ℂ, (B.gauge σ).node (B.arch σ))

end Block

def Rule {K : Type} [Field K] [NumberField K] (P : WindowPrice.System K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] (B : J → Block K A) {κ : ℝ} (hk : 0 < κ),
      Allowance P κ (∑ j, (B j).test hk) (∑ j, (B j).fee)

end ErdosWoods.Comparison.Orders.Cascade
