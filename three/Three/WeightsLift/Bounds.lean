import P.M74046

/-!
# The three large weights

In length two the termwise estimate in P.M74046 costs at most
Q^11 + 3 per label. There are at most 22(Q^11 + 3) labels including
the extra columns. In particular the bound 106 Q^22 of §11 holds,
with room to replace 106 by 23.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.WeightsLift
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {ι : Type} [Fintype ι]
  {K : w444176 d 2} {dep : ι → ℕ} {τ : ι → ℝ≥0}

open private w310542 w349137 from P.M74046

private theorem coord (_h : K.w919035) {o i : ℕ} (hi : i ≤ K.Q^11 + 1) :
    ∑ j : Fin 2, (w646265 o i j : ℝ) ≤ (K.Q:ℝ)^11 + 3 := by
  have hi' : (i:ℝ) ≤ (K.Q:ℝ)^11 + 1 := by exact_mod_cast hi
  have u := w310542 (n := 2) o i
  push_cast at u
  linarith only [u,hi']

omit [Fintype ι] in
private theorem first (h : K.w919035) (y : w480783 K dep) :
    ∑ j, (w575901 K dep τ (y,j) : ℝ) ≤ (K.Q:ℝ)^11 + 3 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 y.1)
  · simpa only [w575901, hc, ↓reduceIte] using
      coord h (o := G.w036615.v879376 y.1) (Nat.succ_le_of_lt y.2.2)
  · simp [w575901, hc]
    positivity

omit [Fintype ι] in
private theorem main (h : K.w919035) (x : w028244 K dep) :
    ∑ j, (w717301 K dep τ (x,j) : ℝ) ≤ (K.Q:ℝ)^11 + 3 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact first h y
  · exact coord h (Nat.zero_le _)
  · simp [w717301]
    positivity

private theorem last (h : K.w919035) (hs : w554842 K dep τ) (ω : ι → ℝ≥0)
    (x : w536022 dep) :
    ∑ j, (w520435 K dep τ ω (x,j) : ℝ) ≤ (K.Q:ℝ)^11 + 3 := by
  rcases x with ⟨β, _ | _⟩
  · simp [w520435]
    positivity
  · by_cases hc : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
    · simpa only [w520435, hc, ↓reduceIte] using
        coord h (o := G.w036615.v879376 β) (w614258 hs (G.w036615.v153197 β)).2.1
    · simp [w520435, hc]
      positivity

private theorem total (h : K.w919035) {c : ℕ} (hc : c ≤ 22 * (K.Q^11 + 3)) :
    (c:ℝ) * ((K.Q:ℝ)^11 + 3) ≤ 23 * (K.Q:ℝ)^22 := by
  have hc' : (c:ℝ) ≤ 22 * ((K.Q:ℝ)^11 + 3) := by exact_mod_cast hc
  have h11 : 10000 ≤ (K.Q:ℝ)^11 :=
    (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.w768790 2)).trans
      (h.w360916 (by decide))
  calc
    _ ≤ 22 * ((K.Q:ℝ)^11 + 3) * ((K.Q:ℝ)^11 + 3) := by gcongr
    _ ≤ 23 * (K.Q:ℝ)^22 := by
      have z := mul_le_mul_of_nonneg_left h11 (h.w108856 11).le
      linarith only [z,h11]

private theorem row_sizes (h22 : Fintype.card (w036615 dep) ≤ 22) :
    Fintype.card (w028244 K dep) ≤ 22 * (K.Q^11 + 3) ∧
    Fintype.card (w480783 K dep) ≤ 22 * (K.Q^11 + 3) ∧
    Fintype.card (w536022 dep) ≤ 22 * (K.Q^11 + 3) := by
  have bound := Nat.mul_le_mul_right (K.Q^11 + 3) h22
  have hI : Fintype.card (w028244 K dep) ≤ 22 * (K.Q^11 + 3) := by
    simp only [w028244, w480783, w536022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    exact le_trans (le_of_eq (by ring)) bound
  have hY : Fintype.card (w480783 K dep) ≤ 22 * (K.Q^11 + 3) := by
    simp only [w028244, Fintype.card_sum] at hI
    omega
  have hN : Fintype.card (w536022 dep) ≤ 22 * (K.Q^11 + 3) := by
    simp only [w028244, Fintype.card_sum] at hI
    omega
  exact ⟨hI,hY,hN⟩

theorem cards (h : K.w919035) (h22 : Fintype.card (w036615 dep) ≤ 22) :
    4 * Fintype.card (w028244 K dep) ≤ K.Q ^ 14 ∧
    4 * Fintype.card (w480783 K dep) ≤ K.Q ^ 14 ∧
    4 * Fintype.card (w536022 dep) ≤ K.Q ^ 14 := by
  obtain ⟨hI,hY,hN⟩ := row_sizes (K := K) h22
  have h11 := h.w118401.trans (Nat.le_self_pow (by decide : 11 ≠ 0) K.Q)
  have h14 : 100 * K.Q ^ 11 ≤ K.Q ^ 14 := by
    refine le_trans (b:=K.Q^12) ?_ (Nat.pow_le_pow_right (by have := h.w118401; omega) (by decide))
    rw [pow_succ' K.Q 11]
    exact Nat.mul_le_mul_right _ h.w118401
  omega

theorem sharp (h : K.w919035) (hs : w554842 K dep τ) (h22 : Fintype.card (w036615 dep) ≤ 22) :
    ∑ x, (w575901 K dep τ x : ℝ) ≤ 23 * (K.Q:ℝ)^22 ∧
    ∑ x, (w717301 K dep τ x : ℝ) ≤ 23 * (K.Q:ℝ)^22 ∧
    ∀ ω, ∑ x, (w520435 K dep τ ω x : ℝ) ≤ 23 * (K.Q:ℝ)^22 := by
  obtain ⟨hI,hY,hN⟩ := row_sizes (K := K) h22
  exact ⟨(w349137 _ _ (first h)).trans (total h hY), (w349137 _ _ (main h)).trans (total h hI),
    fun ω => (w349137 _ _ (last h hs ω)).trans (total h hN)⟩

theorem weights (h : K.w919035) (hs : w554842 K dep τ) (h22 : Fintype.card (w036615 dep) ≤ 22) :
    ∑ x, (w575901 K dep τ x : ℝ) ≤ 106 * (K.Q:ℝ)^22 ∧
    ∑ x, (w717301 K dep τ x : ℝ) ≤ 106 * (K.Q:ℝ)^22 ∧
    ∀ ω, ∑ x, (w520435 K dep τ ω x : ℝ) ≤ 106 * (K.Q:ℝ)^22 := by
  have hu : 23 * (K.Q:ℝ)^22 ≤ 106 * (K.Q:ℝ)^22 := by gcongr; norm_num
  obtain ⟨h₁,h₂,h₃⟩ := sharp h hs h22
  exact ⟨h₁.trans hu,h₂.trans hu,fun ω => (h₃ ω).trans hu⟩

end ErdosWoods.Three.WeightsLift
