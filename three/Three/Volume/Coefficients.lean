import Three.Volume.Profile

/-!
# Extracting coefficients for the lower test

Adapted from Project 11, P.M79791. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators NNReal
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961 w357961.v747052 MvPolynomial
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 w207321 w478944 w957165 v834982)
open w357961.w560388.w846893 (v174850 v973332 v129527 w722469 w461399 w181772 w935783 w582451 w807993 v411299 w240864 w084218 w502878 w664217)
open private w062616 w173951 w058274 w724769 w602300 w709932 w344028 w829802 from P.M79791

theorem coefficients : CoefficientStep := by
  intro scale w278090 p _ ι _ _ dep n a e σ width₀ S ρ z K U hK w629422 hU hUK c hc
  obtain ⟨h80, w376869, h2, w777271, -, -, w850987, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, w469651⟩ := w278090 p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := parameters (Fintype.card (v973332 dep)) n a e σ width₀
  have hb : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.tolerance
  have w872332 : (1 : ℝ) ≤ Fintype.card (v973332 dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have w595136 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le w595136
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have w291740 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have w807147 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((v834982 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((v834982 dep T).card : ℝ) ≤ Fintype.card (v973332 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have w647932 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard w647932, (v834982 dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.w432579]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.v860310]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (w646443 p)]
  intro f
  have key : w173951 ρ f (x ()) ∈ w807993 p dep (w646443 p) 1 ((1 - e) * P.N) := by
    refine w062616 (hd.w265309 z) ?_
    rw [← hd.ker _ w291740, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e)) ⊔
      (w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 Finset.univ) (2 * e * P.N) ⊓
        w240864 p dep (w646443 p) 1 ((1 - e) * P.N)) := w629422 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := w344028 _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : w722469 p dep (w646443 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : w173951 ρ f (x ()) ∈ w582451 p dep (w646443 p) (w502878 Finset.univ) (2 * e * P.N) :=
      w602300 ρ f (hU hx) fun a t ht hat => by
        change w935783 p (w502878 Finset.univ) a ≤ 2 * e * P.N
        have h1 : w502878 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [w502878]
        rw [hat, h1]
        exact ht
    rw [w709932 hd w291740 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← w724769 hd ρ f w807147 w291740]
    exact w829802 hd ρ f w807147 w291740 hO w469651 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra w713276
  exact not_le.2 hc (((mem_restrictSupport_iff (w646443 p)).1 key)
    (mem_support_iff.2 (by rwa [w058274])))

end ErdosWoods.Three.Volume.Two
