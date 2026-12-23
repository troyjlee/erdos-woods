import Three.Ambient.Testing

/-! # Integer parameters, grid indices and their Witt lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Blocks (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

/-- Maximum degree on a line parallel to each of the ten axes. -/
def axisDegree : Fin 10 → ℕ := ![1,3,4,6,8,14,110,3,1,1]

def quota (i : Fin 10) : ℕ := 1677723 * axisDegree i
def edgeAt (i : Fin 10) : ℕ := (4*quota i + 1)^2
def G₀ : ℕ := (4*1677723*110 + 1)^2

theorem edge_le : ∀ i, edgeAt i ≤ G₀ := by decide +kernel

abbrev Box := ∀ i : Fin 10, Fin (edgeAt i+1)
def nodeCount := ∏ i : Fin 10, (edgeAt i+1)
abbrev Params := Fin 10 → ℤ
abbrev Integral := Axis → MvPolynomial (Fin 10) ℤ

def sample (j : Box) : Params := fun i => ((j i).val : ℤ)

def identify (Ξ : Integral) (u : Params) : Axis → ℤ := fun i => eval u (Ξ i)

/-- The family of univariate coordinate slices used for successive interpolation. -/
def Slices (Ξ : Integral) : Prop :=
  ∀ i : Fin 10, ∀ z : Params, ∃ f : Axis → MvPolynomial (Fin 1) ℤ,
    (∀ k, (f k).totalDegree ≤ axisDegree i) ∧
    ∀ t : Fin 1 → ℤ, (fun k => eval t (f k)) = identify Ξ (Function.update z i (t 0))

def lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : Axis → ℤ) : Point p K :=
  fun i => (z i : WittVector p K)

def nodes (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Ξ : Integral) (j : Box) :=
  lift p K (identify Ξ (sample j))

theorem grid_small : G₀ < 2^60 := by decide +kernel

end ErdosWoods.Three.Bridge
