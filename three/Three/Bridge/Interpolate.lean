import Three.Bridge.Grid
import Three.Bridge.Spaces
import Three.Bridge.Short

/-!
# Propagation on the eight-dimensional grid

This is the upper test for the large family of small points in §5.
The first seven coordinates use the two-digit interpolation theorem
`w439130.w846084.w550384` and consume two parts each of the fifteen-part
order budget. The final parameter uses only the first digit and consumes one part.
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

theorem box_of_bounds (u : Params) (h : ∀ i, 0 ≤ u i ∧ u i ≤ (edgeAt i:ℕ)) :
    ∃ j : Box, u = sample j := by
  refine ⟨fun i => ⟨(u i).toNat,by have := h i;omega⟩,?_⟩
  exact funext fun i => (Int.toNat_of_nonneg (h i).1).symm

theorem budget (hl : 0 < L) (i : Fin 8) :
    axisDegree i * ((1+3*e)*L) ≤ (quota i:ℝ) * ((parts i:ℝ)*(109*e*L/15)) := by
  unfold quota parts e
  split_ifs <;> push_cast <;>
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (axisDegree i)) hl.le]

variable [CharP K p] [IsAlgClosed K]

theorem propagate (Ξ : Integral) (h : Slices Ξ)
    (hp : G₀ < p) (hl : 0 < L) (deg : Below (cost K (standard p)) ((1+3*e)*L*p) P)
    (ord : Above (tests (nodes p K Ξ)).grid (109*e*L*p) P)
    (z : Params) :
    (translated Finset.univ (lift p K (identify Ξ z))).ge 1 P := by
  have ep := e_pos
  have eta : 0 < 109*e*L := by positivity
  have hg := (grid_vanish (nodes p K Ξ) eta.le).mp ord
  let θ := 109*e*L/15
  have hθ : 0 < θ := by unfold θ;positivity
  have hdeg := mem_closed ((ordinary (by positivity)).mp deg)
  have fill : ∀ I : Finset (Fin 8), ∀ u : Params,
      (∀ j ∉ I, 0 ≤ u j ∧ u j ≤ (edgeAt j:ℕ)) →
      P ∈ w084218 depth K (lift p K (identify Ξ u)) (w502878 Finset.univ)
        ((15-((∑ j ∈ I, parts j : ℕ):ℝ))*θ) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro u hu
      obtain ⟨j,rfl⟩ := box_of_bounds u (fun i => hu i (by simp))
      rw [show (15-((∑ j ∈ (∅ : Finset (Fin 8)), parts j : ℕ):ℝ))*θ = 109*e*L by simp [θ];ring]
      exact hg j
    | @insert i I hi ih =>
      intro u hu
      obtain ⟨f,hdegf,hsh,hf⟩ := h i u
      have bound : edgeAt i < p := lt_of_le_of_lt (edge_le i) hp
      have hpos : 0 < (parts i:ℝ)*θ := by unfold parts; split <;> positivity
      let r := (15-((∑ j ∈ insert i I, parts j : ℕ):ℝ))*θ
      have ht : ∀ t : Fin 1 → ℤ, (∀ j, 0 ≤ t j ∧ t j ≤ (edgeAt i:ℕ)) →
          P ∈ w084218 depth K (w664217 p K (fun k => eval t (f k))) (w502878 Finset.univ)
            (r+(parts i:ℝ)*θ) := by
        intro t ht
        rw [hf, show r+(parts i:ℝ)*θ = (15-((∑ j ∈ I, parts j : ℕ):ℝ))*θ by
          unfold r
          rw [Finset.sum_insert hi,Nat.cast_add];ring]
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ht 0
        · rw [Function.update_of_ne hji]
          exact hu j (by simp [hji,hj])
      have out : ∀ t : Fin 1 → ℤ, P ∈ w084218 depth K
          (w664217 p K (fun k => eval t (f k))) (w502878 Finset.univ) r := by
        by_cases hj : 7 ≤ i.val
        · rw [show edgeAt i = quota i by simp [edgeAt,hj]] at bound ht
          exact short (quota i) p bound K Axis depth f (axisDegree i) Finset.univ
            ((1+3*e)*L) _ r P depth_le hdegf hpos (budget hl i) hdeg (hsh hj) ht
        · rw [show edgeAt i = w892680 1 2 (quota i) by simp [edgeAt,hj,w892680]] at bound ht
          exact w550384 1 2 (quota i) p bound K Axis depth f (axisDegree i) Finset.univ
            ((1+3*e)*L) _ r P depth_le hdegf hpos (budget hl i) hdeg ht
      specialize out (fun _ => u i)
      rw [hf, Function.update_eq_self] at out
      exact out
  have hz : P ∈ w084218 depth K (lift p K (identify Ξ z)) (w502878 Finset.univ) 0 := by
    simpa [parts_sum] using fill Finset.univ z (by simp)
  obtain ⟨n,t,b⟩ := (vanish _ _ le_rfl).mpr hz
  rw [zero_mul] at b
  exact (translated _ _).mono t (by exact_mod_cast b : 0 < n)

theorem grid_test {a : Point p K} (Ξ : Integral) (h : Slices Ξ)
    (hp : G₀ < p) (hl : 0 < L) (z : Params)
    (agree : ∀ i, truncate (depth i) (a i) =
      truncate (depth i) (lift p K (identify Ξ z) i)) :
    UpperTest p L (109*e) (tests (nodes p K Ξ)).deg
      (tests (nodes p K Ξ)).grid (atPoint a) := by
  intro A deg ord
  exact vanishing (propagate Ξ h hp hl deg ord z) (fun i _ => agree i)

#print axioms grid_test
end ErdosWoods.Three.Bridge
