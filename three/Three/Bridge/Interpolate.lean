import Three.Bridge.Grid
import Three.Bridge.Spaces
import P.M85002

/-!
# Propagation on the ten-dimensional grid

This is the upper test for the large family of small points in §5.
The input from project 11 is the all-degrees interpolation theorem
`w439130.w846084.w550384`, with factorial (2 − 1)! = 1.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open w357961.w560388.w846893

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}


open w439130.w846084
open WittVector

theorem grid_size : w892680 10 2 M₀ = G₀ := by decide +kernel

theorem box_of_bounds (u : Params) (h : ∀ i, 0 ≤ u i ∧ u i ≤ (w892680 10 2 M₀:ℕ)) :
    ∃ j : Box, u = sample j := by
  simp only [grid_size] at h
  refine ⟨fun i => ⟨(u i).toNat,by have := h i;omega⟩,?_⟩
  exact funext fun i => (Int.toNat_of_nonneg (h i).1).symm

theorem budget (hl : 0 < L) :
    (111:ℕ) * ((1+3*e)*L) ≤ (M₀:ℝ) * (25*e*L) := by
  unfold M₀ e
  push_cast
  linarith only [hl]

variable [CharP K p] [IsAlgClosed K]

theorem propagate (Ξ : Integral) (h : ∀ i, (Ξ i).totalDegree ≤ 111)
    (hp : G₀ < p) (hl : 0 < L) (deg : Below (cost K (standard p)) ((1+3*e)*L*p) P)
    (ord : Above (tests (nodes p K Ξ)).grid (25*e*L*p) P)
    (z : Params) :
    (translated Finset.univ (lift p K (identify Ξ z))).ge 1 P := by
  have ep := e_pos
  have eta : 0 < 25*e*L := by positivity
  have hg := (grid_vanish (nodes p K Ξ) eta.le).mp ord
  have bound : w892680 10 2 M₀ < p := by rwa [grid_size]
  have hi := w550384 10 2 M₀ p bound K Axis depth Ξ 111 Finset.univ
    ((1+3*e)*L) (25*e*L) 0 P depth_le h eta (budget hl)
    (mem_closed ((ordinary (by positivity)).mp deg))
  have hz : P ∈ w084218 depth K (lift p K (identify Ξ z)) (w502878 Finset.univ) 0 := by
    apply hi _ z
    intro ω ho
    obtain ⟨j,rfl⟩ := box_of_bounds ω ho
    rw [zero_add]
    exact hg j
  obtain ⟨n,t,b⟩ := (vanish _ _ le_rfl).mpr hz
  rw [zero_mul] at b
  exact (translated _ _).mono t (by exact_mod_cast b : 0 < n)

theorem grid_test {a : Point p K} (Ξ : Integral) (h : ∀ i, (Ξ i).totalDegree ≤ 111)
    (hp : G₀ < p) (hl : 0 < L) (z : Params)
    (agree : ∀ i, truncate (depth i) (a i) =
      truncate (depth i) (lift p K (identify Ξ z) i)) :
    UpperTest p L (25*e) (tests (nodes p K Ξ)).deg
      (tests (nodes p K Ξ)).grid (atPoint a) := by
  intro A deg ord
  exact vanishing (propagate Ξ h hp hl deg ord z) (fun i _ => agree i)

#print axioms grid_test
end ErdosWoods.Three.Bridge
