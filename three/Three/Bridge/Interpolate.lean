import Three.Bridge.Grid
import Three.Bridge.Spaces
import Three.Bridge.Short
import Three.Bridge.Anisotropic

/-!
# Propagation through five of the six parameters

The parameter in position 3 is held fixed. It retains two shares of
the order for the final interpolation along the reciprocal curve.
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

theorem budget (hl : 0 < L) (i : Fin 6) :
    axisDegree i * ((1+3*e)*L) ≤ (quota i:ℝ) * ((parts i:ℝ)*(11*e*L/11)) := by
  unfold quota parts e
  split_ifs <;> push_cast <;>
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (axisDegree i)) hl.le]

variable [CharP K p] [IsAlgClosed K]

theorem propagate (Ξ : Integral) (h : Slices Ξ)
    (hp : G₀ < p) (hl : 0 < L) (deg : Below (cost K (standard p)) ((1+3*e)*L*p) P)
    (ord : Above (tests (nodes p K Ξ)).grid (11*e*L*p) P)
    (z : Params) (hz : 0 ≤ z 3 ∧ z 3 ≤ (slices + 1 : ℕ)) :
    Above (translated Finset.univ (lift p K (identify Ξ z))) (2*e*L*p) P := by
  have ep := e_pos
  have eta : 0 < 11*e*L := by positivity
  have hg := (grid_vanish (nodes p K Ξ) eta.le).mp ord
  let θ := 11*e*L/11
  have hθ : 0 < θ := by unfold θ;positivity
  have hdeg := mem_closed ((ordinary (by positivity)).mp deg)
  have fill : ∀ I : Finset (Fin 6), 3 ∉ I → ∀ u : Params,
      (∀ j ∉ I, 0 ≤ u j ∧ u j ≤ (edgeAt j:ℕ)) →
      P ∈ w084218 depth K (lift p K (identify Ξ u)) (w502878 Finset.univ)
        ((11-((∑ j ∈ I, parts j : ℕ):ℝ))*θ) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro _ u hu
      obtain ⟨j,rfl⟩ := box_of_bounds u (fun i => hu i (by simp))
      rw [show (11-((∑ j ∈ (∅ : Finset (Fin 6)), parts j : ℕ):ℝ))*θ = 11*e*L by simp [θ];ring]
      exact hg j
    | @insert i I hi ih =>
      intro hi₃ u hu
      have ne : i ≠ 3 := fun h => hi₃ (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨f,hdegf,hsh,hf⟩ := h i u
      have bound : edgeAt i < p := lt_of_le_of_lt (edge_le i) hp
      have hpos : 0 < (parts i:ℝ)*θ := by unfold parts; split <;> positivity
      let r := (11-((∑ j ∈ insert i I, parts j : ℕ):ℝ))*θ
      have ht : ∀ t : Fin 1 → ℤ, (∀ j, 0 ≤ t j ∧ t j ≤ (edgeAt i:ℕ)) →
          P ∈ w084218 depth K (w664217 p K (fun k => eval t (f k))) (w502878 Finset.univ)
            (r+(parts i:ℝ)*θ) := by
        intro t ht
        rw [hf, show r+(parts i:ℝ)*θ = (11-((∑ j ∈ I, parts j : ℕ):ℝ))*θ by
          unfold r
          rw [Finset.sum_insert hi,Nat.cast_add];ring]
        apply ih (fun ht => hi₃ (Finset.mem_insert_of_mem ht))
        intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ht 0
        · rw [Function.update_of_ne hji]
          exact hu j (by simp [hji,hj])
      have out : ∀ t : Fin 1 → ℤ, P ∈ w084218 depth K
          (w664217 p K (fun k => eval t (f k))) (w502878 Finset.univ) r := by
        by_cases hj : 5 ≤ i.val
        · rw [show edgeAt i = quota i by simp [edgeAt,ne,hj]] at bound ht
          exact short (quota i) p bound K Axis depth f (axisDegree i) Finset.univ
            ((1+3*e)*L) _ r P depth_le hdegf hpos (budget hl i) hdeg (hsh hj) ht
        · by_cases hi0 : i = 0
          · rw [show edgeAt i = (2*quota i+1)^2 by subst i; rfl] at ht
            exact line (quota i) p (quota_pos i) ((enough i).trans hp.le)
              K Axis depth f (axisDegree i) Finset.univ
              ((1+3*e)*L) _ r P depth_le hdegf hpos (budget hl i) hdeg ht
          rw [show edgeAt i = 4*axisDegree i*(2*498502+1)^2 by simp [edgeAt,ne,hj,hi0]] at ht
          refine thinLine 498502 (axisDegree i) p (by decide) (axis_pos i) ((thin_enough i).trans hp.le)
            K Axis depth f Finset.univ ((1+3*e)*L) _ r P depth_le hdegf hpos ?_ ?_ hdeg ht
          · unfold e;positivity
          · simp only [parts,hj,↓reduceIte,θ,e]
            push_cast
            linarith only [hl]
      specialize out (fun _ => u i)
      rw [hf, Function.update_eq_self] at out
      exact out
  let I : Finset (Fin 6) := Finset.univ.erase 3
  have hsum : ∑ j ∈ I, parts j = 9 := by decide +kernel
  have hh := fill I (Finset.notMem_erase _ _) z fun j h => by
    have h3 : j = 3 := by simpa [I] using h
    subst j
    simpa [edgeAt] using hz
  rw [hsum,show (11-((9:ℕ):ℝ))*θ = 2*e*L by unfold θ; push_cast; ring] at hh
  exact (vanish _ _ (by positivity)).mpr hh

#print axioms propagate
end ErdosWoods.Three.Bridge
