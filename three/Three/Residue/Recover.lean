import Three.Residue.Transport
import P.M71891

/-!
# Return from a fixed comparison to the interval predicate

Specialization of M71891. The projection on the span of L raises
height by at most the narrow budget defined in Scale. Truncation followed by transport handles all other
representatives of the same interval law.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open v645675

namespace Window
variable [v080436] {s : Sc} (h : Window s) {A : v746865} {d : v622112 A}
    (hA : d.w339979 2000) (𝒮 : w181769.w889322 A 2 10 s)
include h hA

theorem transfer {x : ∀ p, (w131897 → ZMod ((p.1 : ℕ) ^ 2)) → (𝒮 p).W.M.F}
    {y : A.M.F} {L : w131897 → ℤ} {z ς e ε D : ℝ}
    (hx : ∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) (hz : s.w637976 2 10 ≤ z)
    (hL : v322820 s.J z L) (hy : IsRat d y (v594492 s + 1) D)
    (hl : w181769.w076961 𝒮 ς e y x L) (hς : ς ≤ ε) (he : e + s.w109547 1 ≤ ε) :
    w181769.w978549 d 𝒮 x z ε D := by
  intro L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (h.change 𝒮 ς e _ x _ L' hx (h.law z L' hz hL') hg
    (hl.g (fun p => (hx p).1) hL.v807956 g)).mono hς he⟩

theorem recover (j : ℕ) (α z ς e ε D : ℝ) (L : w131897 → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F) (hj : j < 2) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hz : s.w637976 2 10 ≤ z) (hL : v322820 s.J z L)
    (hw : IsRat d w (32 * v594492 s) D) (hD : D ≤ 2 * s.J ^ 2)
    (hl : w953472 ς fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105 (u p)) ≤ e)
    (hu : ∀ p E, w648824 s E L → dist (w831599 L (u p)) ((𝒮 p).T.w950745 j α E) ≤ s.w109547 1)
    (hς : ς + s.w109547 1 ≤ ε) (he : e + 4 * s.w109547 1 ≤ ε) (hε : ε ≤ 1 / 2) :
    w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) z ε (D + narrow s) := by
  have l1 : 1 ≤ s.lam := by linarith only [h.scale]
  have p1 := h.tiny 1
  have tiny : loss s.lam ≤ s.w109547 1 := by
    rw [loss, Sc.w109547, pow_one, one_div]
    exact inv_anti₀ h.positive (by linarith only [h.positive])
  have hw₀ : 0 ≤ v489123 (v066965 s) := by linarith only [h.window.w622578,h.window.pos]
  have ht := h.pos
  have hp := h.positive
  have pay : (samples s : ℝ) * fee s (32 * v594492 s) ≤ narrow s := by
    calc
      _ ≤ 2 * (s.lam ^ 3) * fee s (32 * v594492 s) :=
        mul_le_mul_of_nonneg_right h.qhigh (by unfold fee; have := h.friction_pos; positivity)
      _ = s.lam ^ 3 * (64 * v594492 s * friction s) := by unfold fee; ring
      _ ≤ s.lam ^ 3 * (v594492 s * v594492 s ^ 2) := by
        rw [show 64 * v594492 s * friction s = v594492 s * (64 * friction s) by ring, sq]
        have := h.friction_pos
        gcongr
        · linarith only [h.big]
        · exact h.friction_small
      _ ≤ narrow s := by
        refine le_trans ?_ h.narrow_floor
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by positivity)
  obtain ⟨w', rat, -, good⟩ := h.projectAt hA 𝒮 L u
    (by linarith only [h.big] : 2 ≤ 32 * v594492 s)
    ((le_mul_of_one_le_left (by positivity) l1).trans h.high) pay le_rfl
    hL.v807956 hw l1 le_rfl h.high hD
  have lift : w181769.w076961 𝒮 (ς + s.w109547 1) (e + 2 * s.w109547 1) w'
      (fun p => (𝒮 p).T.w950745 j α) L :=
    (hl.v873474 good).mono (by linarith) fun p ⟨h₁,h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).w739804] at h₃
      linarith [dist_triangle (A.w420401 p.1 w') ((𝒮 p).v133105 (w831599 L (u p)))
        ((𝒮 p).v133105 ((𝒮 p).T.w950745 j α E))]
  have unit : √(2 * v489123 (v066965 s)) ≤ 1 :=
    Real.sqrt_le_one.2 (by linarith only [h.window.w433810,h.eta.2])
  obtain ⟨y, hy, hlift⟩ := h.truncate 𝒮 hA _ _ _ _ w' _ L
    (fun p E hE => ⟨((𝒮 p).T.w793428 j hj α hα E hE).1,
      (w070728 _ hj hα hw₀ hE).trans (by simpa using unit), ((w678998 _ hj hα).w252960 E hE).v463997⟩)
    (h.law z L hz hL) (by linarith) (by linarith) rat lift
  exact h.transfer hA 𝒮 (fun p => ⟨(w678998 _ hj hα).eqv,w294548 _ hj hα⟩)
    hz hL hy hlift hς (by linarith)

end Window
end ErdosWoods.Three.Residue
