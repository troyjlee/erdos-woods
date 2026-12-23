import Three.Ambient.Testing

/-! # Integer parameters, grid indices and their Witt lifts -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Blocks (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

def M₀ : ℕ := 18622724
def G₀ : ℕ := (40*M₀ + 1)^2

abbrev Box := Fin 10 → Fin (G₀+1)
abbrev Params := Fin 10 → ℤ
abbrev Integral := Axis → MvPolynomial (Fin 10) ℤ

def sample (j : Box) : Params := fun i => ((j i).val : ℤ)

def identify (Ξ : Integral) (u : Params) : Axis → ℤ := fun i => eval u (Ξ i)

def lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (z : Axis → ℤ) : Point p K :=
  fun i => (z i : WittVector p K)

def nodes (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Ξ : Integral) (j : Box) :=
  lift p K (identify Ξ (sample j))

theorem grid_small : G₀ < 2^600 := by decide +kernel

end ErdosWoods.Three.Bridge
