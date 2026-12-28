import Three.Volume.Profile

/-!
# Upper polynomial test for the two-scale chart

Adapted from Project 11, P.M76110. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 w420888 v834982 w957165)
open w357961.w560388.w846893 (v174850 v973332 v129527 w935783 w582451 w807993 w502878)
open private w520281 w837784 w766450 w843908 w792762 w005429 from P.M76110

theorem upper : UpperStep := by
  intro scale shift len w278090 w305471 word point p _ ι _ _ dep n a e σ width₀ S z w ws T T' x x' hT hTT' hz
  set P := parameters (Fintype.card (v973332 dep)) n a e σ width₀
  obtain ⟨hΔ, w262005, heN, w654005, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (v973332 dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.tolerance
  have hσ1 : 1 ≤ σ := by nlinarith
  have w205544 : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have w128625 : 0 < P.N := by linarith
  have w525176 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) w128625)
      w525176 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have w326665 := w278090 p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (w213154 w ws T (x + x' + gap dep e T T'))
    (w837784 _ w ws T _ fun _ => hT)
  have w993545 := w305471 p ι dep n a e σ S z T' x' hT'
  set w473444 := (w213154 w ws T (x + x' + gap dep e T T')).eval S.Z.v452872
  have w121828 : ∀ v ∈ w :: ws, S.Z.v452872 (.t v T (x + x' + gap dep e T T')) ≤ w473444 :=
    w520281 S.Z.v452872 w ws T _
  have w985018 : S.Z.L.lift (S.X.v129527 P) ≤ w473444 := le_sup_right.trans (w121828 w List.mem_cons_self)
  set sz : Set (v973332 dep → ℕ) :=
    {t | ∑ β ∈ v834982 dep T', (w614340 p t β - P.Δ + 6) ≤ x' * P.N} with w240261
  have w579418 : (S.Z.G.v121055 sz).v945542 (S.Z.ϱ 0) ≤ w473444 := by
    rw [map_zero, Sub.w661116]
    exact bot_le
  have w081924 : ∀ f g, (S.Z.G.v121055 sz).v945542 (S.Z.ϱ f) ≤ w473444 →
      (S.Z.G.v121055 sz).v945542 (S.Z.ϱ g) ≤ w473444 → (S.Z.G.v121055 sz).v945542 (S.Z.ϱ (f + g)) ≤ w473444 :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.w588601 _ _ _).trans (sup_le hf hg)
  have hsub : v834982 dep T ⊆ v834982 dep T' := fun β hβ => by
    simp only [v834982, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((v834982 dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have w800715 : ∀ v ∈ w :: ws, ∀ φ ∈ w582451 p dep (w646443 p) (w502878 T) (x * P.N),
      (S.Z.G.v121055 sz).v945542 (S.Z.ϱ (S.E v * φ)) ≤ w473444 := by
    intro v w573381 φ hφ
    rw [map_mul, Sub.w135733]
    refine (Sub.w316784 _ (w766450 shift S.Z.tow404550 (w502878 T) φ
      (s' := {t | ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤ (x + x' + gap dep e T T') * P.N})
      ?_)).trans
      (le_sup_left.trans (w121828 v w573381))
    intro c hc u t ht hut
    have hc' : w935783 p (w502878 T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [w843908, w843908] at hut
    have hmono :
        ∑ β ∈ v834982 dep T, w614340 p t β ≤ ∑ β ∈ v834982 dep T', w614340 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => w792762 t β
    rw [w240261] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((v834982 dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((v834982 dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    unfold gap
    split
    · subst T'
      linarith
    split
    · rename_i hc16
      have eq : 16 * ((v834982 dep T).card:ℝ) = b := by rw [hb]; exact_mod_cast hc16
      have bound := mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ P.Δ - 6)
      linarith only [ht,hut,hc',hmono,bound,heN,congrArg (fun y : ℝ => y * (P.Δ - 6)) eq, hb1]
    nlinarith
  have w539582 : ∀ χ ∈ w807993 p dep (w646443 p) 1 ((1 + e) * P.N),
      (S.Z.G.v121055 sz).v945542 (S.Z.ϱ χ) ≤ w473444 := by
    intro χ hχ
    refine (w766450 shift S.Z.tow404550 1 χ ?_).trans
      (w326665.2.2.1.trans w985018)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ w935783 p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := w005429 (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have w172296 : S.Z.v452872 (.t z T' x') ≤ w473444 := by
    refine sup_le ?_ w985018
    obtain ⟨y, hy, χ, hχ, w047063⟩ := Submodule.mem_sup.1 hE
    rw [← w047063]
    refine w081924 y χ ?_ (w539582 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.v121055 sz).v945542 (S.Z.ϱ f) ≤ w473444) hy
      (fun v f hf => ?_) w579418 w081924
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.v121055 sz).v945542 (S.Z.ϱ f) ≤ w473444) hf
      (fun w573381 g hg => ?_) w579418 w081924
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact w800715 v w573381 φ hφ
  set w061356 := w185648 S.X.tow207321 P (.t z T' x')
  set J := (w213154 w ws T (x + x' + gap dep e T T')).eval (w185648 S.X.tow207321 P)
  have w057256 : w061356 ≤ S.X.M P := sup_le inf_le_left w326665.2.1
  have w392308 : S.X.v436134 P ≤ w061356 := w326665.1.trans le_sup_right
  have hlen := ((len p (v973332 dep) (w957165 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tow207321 P S.Z.G
    (w614340 p) S.Z.L w061356 J w057256).1 w392308 (w326665.1.trans hW.1.1) hW.1.2).1
  have hrel : w919496.rel (S.Z.L.lift w061356) (S.Z.L.lift J) ≤
      w919496.rel (S.Z.L.lift w061356) (S.Z.v452872 (.t z T' x')) :=
    sub_le_sub_left (w919496.strict.monotone (inf_le_inf_left _ (w172296.trans hW.2.1))) _
  have w346004 : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc w919496.rel w061356 J ≤ w919496.rel (S.Z.L.lift w061356) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [w993545.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) w346004.le

end ErdosWoods.Three.Volume.Two
