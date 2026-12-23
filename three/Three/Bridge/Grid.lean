import Three.Ambient.Testing

/-! # Integer parameters, grid indices and their Witt lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Compact (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

/-- Maximum degree on a line parallel to each of the seven axes. -/
def axisDegree : Fin 7 → ℕ := ![3,6,8,12,30,360,1]

def parts (i : Fin 7) : ℕ := if 6 ≤ i.val then 1 else 2

theorem parts_sum : ∑ i, parts i = 13 := by decide +kernel

def quota (i : Fin 7) : ℕ := (if 6 ≤ i.val then 2591877 else 1295939) * axisDegree i
def edgeAt (i : Fin 7) : ℕ := if 6 ≤ i.val then quota i else (4*quota i + 1)^2
def G₀ : ℕ := (4*1295939*360 + 1)^2

theorem edge_le : ∀ i, edgeAt i ≤ G₀ := by decide +kernel

abbrev Box := ∀ i : Fin 7, Fin (edgeAt i+1)
def nodeCount := ∏ i : Fin 7, (edgeAt i+1)
abbrev Params := Fin 7 → ℤ
abbrev Integral := Axis → MvPolynomial (Fin 7) ℤ

def sample (j : Box) : Params := fun i => ((j i).val : ℤ)

def identify (Ξ : Integral) (u : Params) : Axis → ℤ := fun i => eval u (Ξ i)

/-- The family of univariate coordinate slices used for successive interpolation. -/
def Slices (Ξ : Integral) : Prop :=
  ∀ i : Fin 7, ∀ z : Params, ∃ f : Axis → MvPolynomial (Fin 1) ℤ,
    (∀ k, (f k).totalDegree ≤ axisDegree i) ∧
    (6 ≤ i.val → ∀ k, 1 < depth k → ∃ z, f k = C z) ∧
    ∀ t : Fin 1 → ℤ, (fun k => eval t (f k)) = identify Ξ (Function.update z i (t 0))

def lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : Axis → ℤ) : Point p K :=
  fun i => (z i : WittVector p K)

def nodes (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Ξ : Integral) (j : Box) :=
  lift p K (identify Ξ (sample j))

theorem grid_small : G₀ < 2^64 := by decide +kernel

end ErdosWoods.Three.Bridge
