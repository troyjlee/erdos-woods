import Three.Ambient.Testing

/-! # Integer parameters, grid indices and their Witt lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Grouped (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

/-- Maximum degree on a line parallel to each of the six axes. -/
def axisDegree : Fin 6 → ℕ := ![3,12,49,11,89,1]

/-- Each quadratic edge receives two shares, each linear edge one. -/
def parts (i : Fin 6) : ℕ := if i = 3 ∨ 5 ≤ i.val then 1 else 2

theorem parts_sum : ∑ i, parts i = 10 := by decide +kernel

def quota (i : Fin 6) : ℕ := (if i = 3 ∨ 5 ≤ i.val then 864549 else 432275) * axisDegree i
def slices : ℕ := 1729097
/-- After the last parameter has been interpolated, the first base
can vary with V fixed. Its largest required degree falls from 12 to 9. -/
def gridDegree (i : Fin 6) := if i = 1 then 9 else axisDegree i

def edgeAt (i : Fin 6) : ℕ := if i = 3 then slices + 1 else if 5 ≤ i.val then quota i else
  (2*gridDegree i-1)*(432275+1)^2
def G₀ : ℕ := 8*(2*432275*89 + 1)^2

theorem quota_pos : ∀ i, 0 < quota i := by decide +kernel

theorem enough : ∀ i, 8*(2*quota i + 1)^2 ≤ G₀ := by decide +kernel

theorem thin_enough : ∀ i, 8*axisDegree i*(2*432275+1)^2 ≤ G₀ := by decide +kernel
theorem axis_large : ∀ i : Fin 6, i.val < 5 → 2 ≤ axisDegree i := by decide +kernel
theorem axis_pos : ∀ i, 0 < axisDegree i := by decide +kernel

theorem edge_le : ∀ i, edgeAt i ≤ G₀ := by decide +kernel

abbrev Box := ∀ i : Fin 6, Fin (edgeAt i+1)
def nodeCount := ∏ i : Fin 6, (edgeAt i+1)
abbrev Params := Fin 6 → ℤ
abbrev Integral := Axis → MvPolynomial (Fin 6) ℤ

def sample (j : Box) : Params := fun i => ((j i).val : ℤ)

def identify (Ξ : Integral) (u : Params) : Axis → ℤ := fun i => eval u (Ξ i)

/-- The family of univariate coordinate slices used for successive interpolation. -/
def Slices (Ξ : Integral) : Prop :=
  ∀ i : Fin 6, ∀ z : Params, ∃ f : Axis → MvPolynomial (Fin 1) ℤ,
    (∀ k, (f k).totalDegree ≤ axisDegree i) ∧
    (5 ≤ i.val → ∀ k, 1 < depth k → ∃ z, f k = C z) ∧
    ∀ t : Fin 1 → ℤ, (fun k => eval t (f k)) = identify Ξ (Function.update z i (t 0))

def lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : Axis → ℤ) : Point p K :=
  fun i => (z i : WittVector p K)

def nodes (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Ξ : Integral) (j : Box) :=
  lift p K (identify Ξ (sample j))

theorem grid_small : G₀ < 2^64 := by decide +kernel

end ErdosWoods.Three.Bridge
