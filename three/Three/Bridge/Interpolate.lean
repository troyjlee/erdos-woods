import Three.Bridge.Recenter
import Three.Bridge.Spaces
import Three.Bridge.Short
import Three.Bridge.Anisotropic

/-!
# Propagation through five of the six parameters

Parameter 5 is interpolated first, leaving V free to adjust when
parameter 1 varies. The parameter in position 3 is held fixed. It retains one share of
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
    axisDegree i * ((1+3*e)*L) ≤ (quota i:ℝ) * ((parts i:ℝ)*(11*e*L/10)) := by
  unfold quota parts e
  split_ifs <;> push_cast <;>
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (axisDegree i)) hl.le]

variable [CharP K p] [IsAlgClosed K]

theorem propagate (k : Grouped.Row)
    (hp : G₀ < p) (hl : 0 < L) (deg : Below (cost K (standard p)) ((1+3*e)*L*p) P)
    (ord : Above (tests (nodes p K (graph (Grouped.weight k)))).grid (11*e*L*p) P)
    (z : Params) (hz : 0 ≤ z 3 ∧ z 3 ≤ (slices + 1 : ℕ)) :
    Above (translated Finset.univ (lift p K (identify (graph (Grouped.weight k)) z))) (11*e*L/10*p) P := by
  set Ξ := graph (Grouped.weight k)
  have h : Slices Ξ := graph_slices k
  have ep := e_pos
  have eta : 0 < 11*e*L := by positivity
  have hg := (grid_vanish (nodes p K (graph (Grouped.weight k))) eta.le).mp ord
  let θ := 11*e*L/10
  have hθ : 0 < θ := by unfold θ;positivity
  have hdeg := mem_closed ((ordinary (by positivity)).mp deg)
  -- Interpolating the short parameter first costs one share.
  have last : ∀ u : Params, (∀ j, j ≠ 5 → 0 ≤ u j ∧ u j ≤ (edgeAt j:ℕ)) →
      P ∈ w084218 depth K (lift p K (identify Ξ u)) (w502878 Finset.univ) (9*θ) := by
    intro u hu
    obtain ⟨f,hdegf,hsh,hf⟩ := h 5 u
    have bound : quota 5 < p := (show quota 5 = edgeAt 5 by decide +kernel).trans_lt
      ((edge_le 5).trans_lt hp)
    have ht : ∀ t : Fin 1 → ℤ, (∀ j, 0 ≤ t j ∧ t j ≤ (quota 5:ℕ)) →
        P ∈ w084218 depth K (w664217 p K (fun i => eval t (f i))) (w502878 Finset.univ)
            (9*θ+(parts 5:ℝ)*θ) := by
      intro t ht
      rw [hf, show 9*θ+(parts 5:ℝ)*θ = 11*e*L by norm_num [θ,parts];ring]
      obtain ⟨j,hj⟩ := box_of_bounds (Function.update u 5 (t 0)) fun i => by
        by_cases hi : i = 5
        · subst i
          rw [Function.update_self,show edgeAt 5 = quota 5 by decide +kernel]
          exact ht 0
        rw [Function.update_of_ne hi]
        exact hu i hi
      rw [hj]
      exact hg j
    have out := short (quota 5) p bound K Axis depth f (axisDegree 5) Finset.univ
      ((1+3*e)*L) _ (9*θ) P depth_le hdegf (by norm_num [parts];exact eta)
      (budget hl 5) hdeg (hsh (by decide)) ht (fun _ => u 5)
    rw [hf,Function.update_eq_self] at out
    exact out
  -- The new line has degree nine, even though the original polynomial
  -- expression for T could have degree twelve.
  have pair : ∀ u : Params, (∀ j, j ≠ 1 → j ≠ 5 → 0 ≤ u j ∧ u j ≤ (edgeAt j:ℕ)) →
      P ∈ w084218 depth K (lift p K (identify Ξ u)) (w502878 Finset.univ) (7*θ) := by
    intro u hu
    obtain ⟨f,hf,heq,hs⟩ := recentered K k u (hu 4 (by decide) (by decide)) hp
    rw [← heq]
    apply thinLine 432275 9 p (by decide) (by decide)
      (le_trans (by decide +kernel : 8*9*(2*432275+1)^2 ≤ G₀) hp.le)
      K Axis depth f Finset.univ ((1+3*e)*L) (2*θ) _ P depth_le hf
      (by positivity) (by positivity) _ hdeg
    · intro t ht
      obtain ⟨j,hj⟩ := hs t
      rw [hj, show 7*θ+2*θ = 9*θ by ring]
      apply last
      intro i hi
      rw [Function.update_of_ne hi]
      by_cases eq : i = 1
      · subst i
        rw [Function.update_self,show edgeAt 1 = (2*9-1)*(432275+1)^2 by decide +kernel]
        exact ht 0
      rw [Function.update_of_ne eq]
      exact hu i eq hi
    · unfold θ e
      push_cast
      linarith only [hl]
  have fill : ∀ I : Finset (Fin 6), I ⊆ {0,2,4} → ∀ u : Params,
      (∀ j ∉ I, j ≠ 1 → j ≠ 5 → 0 ≤ u j ∧ u j ≤ (edgeAt j:ℕ)) →
      P ∈ w084218 depth K (lift p K (identify Ξ u)) (w502878 Finset.univ)
        ((7-((∑ j ∈ I, parts j : ℕ):ℝ))*θ) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro _ u hu
      simpa only [Finset.sum_empty,Nat.cast_zero,sub_zero] using pair u (fun i => hu i (by simp))
    | @insert i I hi ih =>
      intro sub u hu
      have mem := sub (Finset.mem_insert_self i I)
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      have ne : i ≠ 3 := by omega
      have h1 : i ≠ 1 := by omega
      have hj : ¬ 5 ≤ i.val := by omega
      obtain ⟨f,hdegf,hsh,hf⟩ := h i u
      have hpos : 0 < (parts i:ℝ)*θ := by unfold parts; split <;> positivity
      let r := (7-((∑ j ∈ insert i I, parts j : ℕ):ℝ))*θ
      have ht : ∀ t : Fin 1 → ℤ, (∀ j, 0 ≤ t j ∧ t j ≤ (edgeAt i:ℕ)) →
          P ∈ w084218 depth K (w664217 p K (fun k => eval t (f k))) (w502878 Finset.univ)
            (r+(parts i:ℝ)*θ) := by
        intro t ht
        rw [hf, show r+(parts i:ℝ)*θ = (7-((∑ j ∈ I, parts j : ℕ):ℝ))*θ by
          unfold r
          rw [Finset.sum_insert hi,Nat.cast_add];ring]
        apply ih (Finset.Subset.trans (Finset.subset_insert i I) sub)
        intro j hj j1 j5
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact ht 0
        · rw [Function.update_of_ne hji]
          exact hu j (by simp [hji,hj]) j1 j5
      have out : ∀ t : Fin 1 → ℤ, P ∈ w084218 depth K
          (w664217 p K (fun k => eval t (f k))) (w502878 Finset.univ) r := by
        rw [show edgeAt i = (2*axisDegree i-1)*(432275+1)^2 by
          simp [edgeAt,gridDegree,ne,hj,h1]] at ht
        refine thinLine 432275 (axisDegree i) p (by decide) (axis_large i (by omega)) ((thin_enough i).trans hp.le)
          K Axis depth f Finset.univ ((1+3*e)*L) _ r P depth_le hdegf hpos ?_ ?_ hdeg ht
        · unfold e;positivity
        · simp only [parts,ne,hj,or_self,↓reduceIte,θ,e]
          push_cast
          linarith only [hl]
      specialize out (fun _ => u i)
      rw [hf, Function.update_eq_self] at out
      exact out
  let I : Finset (Fin 6) := {0,2,4}
  have hsum : ∑ j ∈ I, parts j = 6 := by decide +kernel
  have hh := fill I (Finset.Subset.refl _) z fun j h j1 j5 => by
    simp [I] at h
    have h3 : j = 3 := by omega
    subst j
    simpa [edgeAt] using hz
  rw [hsum,show (7-((6:ℕ):ℝ))*θ = 11*e*L/10 by unfold θ; push_cast; ring] at hh
  exact (vanish _ _ (by positivity)).mpr hh

#print axioms propagate
end ErdosWoods.Three.Bridge
