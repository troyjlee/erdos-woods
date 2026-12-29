import Three.Volume.Profile

/-!
# Extracting coefficients for the lower test

Adapted from Project 11, P.M79791. The auxiliary lemmas from that
module give the translated and graded estimates. For a degree test
only the smaller rounding tolerance is needed. At a translation, we count
the coordinates of its actual support before bounding the lost order.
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
open private w062616 w173951 w058274 w724769 w602300 w709932 w344028 w335706 w843908 w415249 w197140 from P.M79791

section w731238
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, v129527 (w646443 p) dep →ₗ[w646443 p] w461399 p dep (w646443 p) N} {E : (ι → ℤ) → v129527 (w646443 p) dep}

variable {Ω : w322504.{0} (w646443 p)} {κ : ℝ} {X : w207321 p Ω (w957165 dep) κ} {P : w478944} {η : ℝ}
  {w065886 : w128386 X P η E} {h : ℕ}

private theorem rounded (hd : v411299 p dep (w646443 p) π E) (ρ : w065886.w507421 h)
    (f : Module.Dual (w646443 p) w065886.N.tov747052.W) {e : ℝ} (w807147 : (1 - e) * P.N ≤ h) (w291740 : (1 - e) * P.N ≤ p)
    (hO : w065886.L.lift (X.v129527 P) ≤ w065886.G.v121055 {t | (1 - e) * P.N ≤ w404436 p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → w065886.L.lift (w185648 X P (.c ω γ)) ≤
      w065886.G.v121055 {t | (γ - e/1000000) * P.N ≤ w404436 p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ w404436 p 1 t})
    (hT : ∀ T : Finset ι, ((v834982 dep T).card : ℝ) * (P.Δ - 6) ≤ (e - rebate dep T e) * P.N)
    (K : w689164 (w667447 ι (ι → ℤ))) :
    K.v783589 v732368 → ∀ x ∈ (K.eval w065886.v452872).1, ∀ F (hF : F ∈ w722469 p dep (w646443 p) ((1 - e) * P.N)),
      F ∈ w451021 p dep P.N ((1 - e) * P.N) (K.map (loosen dep e)) →
        π _ (w173951 ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF w379302
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((w065886.G.v121055 {t | ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤
        θ * P.N}).v945542 (w065886.ϱ (E z))).1 ⊔ (w065886.L.lift (X.v129527 P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have w232266 : F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 T) ((θ + e - rebate dep T e) * P.N) ⊓
        w240864 p dep (w646443 p) 1 ((1 - e) * P.N) := w379302
      have w164261 := (Submodule.mem_inf.1 w232266).1
      change π _ (w173951 ρ f ((w065886.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [w415249, map_add, LinearMap.add_apply, w335706 hd ρ f w291740 (hO ho),
        LinearMap.zero_apply, add_zero, w724769 hd ρ f w807147 w291740]
      refine w709932 hd w291740 z T _ ?_ hF w164261
      refine w602300 ρ f hw fun a t ht hat => ?_
      change w935783 p (w502878 T) a ≤ (θ + e - rebate dep T e) * P.N
      have ht' : ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, w843908]
      have w706548 := hT T
      rw [mul_sub] at w706548
      linarith
    | c ω γ =>
      have w232266 : F ∈ w240864 p dep (w646443 p) (fun l => (ω l : ℝ)) ((γ - e/1000000) * P.N) ⊓
        w240864 p dep (w646443 p) 1 ((1 - e) * P.N) := w379302
      have w577641 := (Submodule.mem_inf.1 w232266).1
      have hg := w602300 ρ f (hc ω γ hK hx) (Q := {a | (γ - e/1000000) * P.N ≤
        w935783 p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ w935783 p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e/1000000) * P.N ≤ w935783 p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ w935783 p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have w568271 : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ w291740]
        exact hg'
      rw [← hgg, map_add, w568271, add_zero]
      exact w197140 hd w291740 _ (fun l => (ω l).2) _ hg hF w577641
  | sup x y ihx ihy =>
    intro hK v w573381 F hF w379302
    have hv' : v ∈ (x.eval w065886.v452872).1 ⊔ (y.eval w065886.v452872).1 := w573381
    have w232266 : F ∈ w451021 p dep P.N ((1 - e) * P.N) (x.map (loosen dep e)) ⊓
      w451021 p dep P.N ((1 - e) * P.N) (y.map (loosen dep e)) := w379302
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (w173951 ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [w415249, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 w232266).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 w232266).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v w573381 F hF w379302
    have hv' : v ∈ (x.eval w065886.v452872).1 ⊓ (y.eval w065886.v452872).1 := w573381
    have w232266 : F ∈ w451021 p dep P.N ((1 - e) * P.N) (x.map (loosen dep e)) ⊔
      w451021 p dep P.N ((1 - e) * P.N) (y.map (loosen dep e)) := w379302
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 w232266
    have h₁ := w344028 _ _ _ hF₁
    have h₂ := w344028 _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : w722469 p dep (w646443 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
private theorem annihilate_jets (hd : v411299 p dep (w646443 p) π E)
    {N M r e : ℝ} (hp : M ≤ p) (z : ι → ℤ) {g : v129527 (w646443 p) dep}
    (full : g ∈ w582451 p dep (w646443 p) (w502878 Finset.univ) (r*e*N))
    (cuts : List (Finset ι × ℝ))
    (sub : ∀ d ∈ cuts, g ∈ w582451 p dep (w646443 p) (w502878 d.1) (d.2*e*N))
    {F : v129527 (w646443 p) dep} (hf : F ∈ w722469 p dep (w646443 p) M)
    (h : F ∈ w451021 p dep N M (jets z r e cuts)) :
    π M (E z * g) ⟨F,hf⟩ = 0 := by
  induction cuts generalizing F with
  | nil => exact w709932 hd hp z Finset.univ _ full hf h.1
  | cons d ds ih =>
    change F ∈ w451021 p dep N M (.atom (.t z d.1 (d.2*e))) ⊔
      w451021 p dep N M (jets z r e ds) at h
    obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.1 h
    have a : A ∈ w722469 p dep (w646443 p) M := hA.2
    have b := w344028 _ _ _ hB
    rw [show (⟨A+B,hf⟩ : w722469 p dep (w646443 p) M) = ⟨A,a⟩ + ⟨B,b⟩ from rfl,
      map_add, w709932 hd hp z d.1 _ (sub d (List.mem_cons_self ..)) a hA.1, zero_add]
    exact ih (fun c hc => sub c (List.mem_cons_of_mem _ hc)) b hB

end w731238


theorem coefficients : CoefficientStep := by
  intro scale w278090 p _ ι _ _ dep n a e σ width₀ S r cuts ρ z K U hK w629422 hU hcuts hUK c hc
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
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [mul_nonneg he.1.le w595136]
  have w291740 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have w807147 : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((v834982 dep T).card : ℝ) * (P.Δ - 6) ≤ (e - rebate dep T e) * P.N := fun T => by
    have hcard : ((v834982 dep T).card : ℝ) ≤ Fintype.card (v973332 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have w647932 : 0 ≤ P.Δ := by linarith
    unfold rebate
    split
    · rename_i eq
      have eq' : 16 * ((v834982 dep T).card:ℝ) = Fintype.card (v973332 dep) := by exact_mod_cast eq
      have eqΔ := congrArg (fun y : ℝ => y * (P.Δ - 6)) eq'
      linarith only [eqΔ,h2,hb]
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
    have hF' : F ∈ w451021 p dep P.N ((1 - e) * P.N) (K.map (loosen dep e)) ⊔
      w451021 p dep P.N ((1 - e) * P.N) (jets z r e cuts) := w629422 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := w344028 _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : w722469 p dep (w646443 p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, w344028 _ _ _ hF₂⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : w173951 ρ f (x ()) ∈ w582451 p dep (w646443 p) (w502878 Finset.univ) (r * e * P.N) :=
      w602300 ρ f (hU hx) fun a t ht hat => by
        change w935783 p (w502878 Finset.univ) a ≤ r * e * P.N
        have h1 : w502878 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [w502878]
        rw [hat, h1]
        exact ht
    have sub : ∀ d ∈ cuts, w173951 ρ f (x ()) ∈
        w582451 p dep (w646443 p) (w502878 d.1) (d.2*e*P.N) :=
      fun d hd => w602300 ρ f (hcuts d hd hx) fun a t ht hat => by
        change w935783 p (w502878 d.1) a ≤ d.2*e*P.N
        rw [hat]
        exact ht
    rw [annihilate_jets hd w291740 z hg cuts sub (w344028 _ _ _ hF₂) hF₂, add_zero,
      ← w724769 hd ρ f w807147 w291740]
    exact rounded hd ρ f w807147 w291740 hO w469651 hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra w713276
  exact not_le.2 hc (((mem_restrictSupport_iff (w646443 p)).1 key)
    (mem_support_iff.2 (by rwa [w058274])))

end ErdosWoods.Three.Volume.Two
