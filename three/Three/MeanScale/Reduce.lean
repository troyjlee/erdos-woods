import Three.MeanScale.FineChoice
import P.M99090

/-!
# Reducing the list of queries at the new precision

The shorter level interval gives an atom error at most seven times
the normalized width, leaving one further unit for the finite-place
error. The second prime still avoids the whole prescribed integer.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.MeanScale
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
open w403962.w816080.v235887
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {a : v235887 K dep τ}
open w403962.w816080.v235887.v295377
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)
variable (V : a.v295377)

open private w403962.w816080.v235887.v295377.w529099 from P.M72146
open private w253472 from P.M99090

theorem atom (fine : Accurate V) (h : K.w919035) (hs : w554842 K dep τ)
    (x : G.v995607 dep (ι → ℤ)) (hx : a.w736792 x) :
    a.w122264 (V.w130487 x) (a.w696550 x.y x.s x.t (x.β * K.w338779))
      (7 * unitError K.Q) 3 := by
  have hoff := a.w299417 x.y hx.1
  have hl : |((V.level x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.w338779| ≤
      3*width K := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith only [(V.w281947 x.s x.t x.β).1, fine.high x.s x.t x.β,pos h]
  have hT := a.w813096 h hs 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2
    (w403962.w816080.v235887.v295377.w529099 h V hx.2.1 hoff) hl
  refine hT.mono h hs ?_ le_rfl
  have e : 2 * (3 * width K) / K.w014017 = 6 * unitError K.Q := by
    have := h.w355061.ne'
    rw [width]
    field_simp;ring
  have h32 : 1 / (K.Q : ℝ) ^ 24 ≤ unitError K.Q :=
    (one_div_le_one_div_of_le (h.w108856 5) (h.w360916 (by decide))).trans (rate_lower h)
  rw [e]
  linarith

theorem reduce (fine : Accurate V) (h : K.w919035) (hs : w554842 K dep τ)
    (𝒲 : List (w689164 (G.v995607 dep (ι → ℤ)))) (M : ℤ) (w264725 : ∀ x ∈ 𝒲, x.v783589 a.w736792)
    (hw : (𝒲.map w756867).sum ≤ K.Q) (hM : M ≠ 0) (w625586 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.w473136, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |w919496.val (x.eval V.w130487) -
          w919496.val (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E)| ≤
            w756867 x * (8 * unitError K.Q) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := w464206
  have hμ : 0 ≤ K.μ := h.w837146
  have w601594 : ∀ x ∈ 𝒲, K.level.w992336 (w756867 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, w239044 ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        w919496.v560712 (A.red P (x.eval V.w130487))
          (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E) ≤
            w756867 x * (7 * unitError K.Q + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : w756867 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have w004267 := h.w811410 (i := 1) (j := 9) (by norm_num)
    have w240261 : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at w004267; omega
    have w592256 := v235887.w122264.eval h hs V.w130487
      (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779)) (7 * unitError K.Q) 3 x
      ((w264725 x hx).mono fun i hi => atom V fine h hs i hi) w240261
    exact hmono K.level _ _ _ _ w592256.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have w887369 := (w444176.w977628 h (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
    (w525460 h hs).2.2).1
  have w713276 : K.level.w992336 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map w756867).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.w473136.card := by
    refine h.w580372 ?_
    have h₁ : ((𝒲.map w756867).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.w360916 (i := 1) (j := 20) (by norm_num))
        h.w705503.le
      rw [pow_one] at this
      exact this.trans h.w259884
    have h₃ := h.w473987 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.w768790]) hμ
    linarith [h.w284973]
  obtain ⟨P, w755951, ⟨⟨w310906, w551916⟩, w158248⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (w253472 K.level w756867 (4 * K.μ) _ 𝒲 w601594)
        (hdvd K.level M (K.Q * K.J) hM w625586)) w713276) w887369) hcard
  refine ⟨P, w755951, w158248, w551916.1, E, hE.1, fun x hx => ?_⟩
  have hd := (w310906 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.w987722.1])⟩
  have hQ : 1 / (K.Q : ℝ)^60 ≤ unitError K.Q :=
    (one_div_le_one_div_of_le (h.w108856 5) (h.w360916 (by decide))).trans (rate_lower h)
  have w107972 : w919496.val (A.red P (x.eval V.w130487)) = w919496.val (x.eval V.w130487) :=
    A.w884336 P _
  rw [← w107972]
  refine (w919496.w318761 _ _).trans (hd.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

#print axioms reduce
end ErdosWoods.Three.MeanScale
