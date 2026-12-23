import Three.Volume.Profile

/-!
# Removing one coordinate at the sharper tail threshold

Adapted from Project 11, P.M28370. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 v080436 w733344 w420888 w207321 w478944 w957165 w340883)
open w357961.w560388.w846893 (v973332)
open private w870226 w750709 w416304 w841902 w877779 w229621 from P.M28370

/-- The permitted separation depends on the depth of the displaced
coordinate, even when the box is defined with a single common amplitude. -/
def DepthTail : Prop := EveryChart fun p _ _ _ _ dep n a _ σ _ S _ P =>
  ∀ (I : Finset (v973332 dep)), ∀ β ∉ I, ∀ r δ : ℝ, 0 ≤ r →
    (β.1.2 + 1) * (r + δ) ≤ (n:ℝ) * a → 4 * P.Δ + P.N + 24 ≤ δ * σ →
  w553964 (S.Z.G.v121055 {t | ∀ β', w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-r ^ 2 / 4) * (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)

/-- Any one-coordinate tail estimate can be substituted in the kernel bound. -/
def PricedTail : Prop := EveryChart fun p _ _ _ _ dep n a _ σ _ S _ P =>
  ∀ (I : Finset (v973332 dep)), ∀ β ∉ I, ∀ r δ : ℝ, 0 ≤ r →
    (β.1.2 + 1) * (r + δ) ≤ (n:ℝ) * a → 4 * P.Δ + P.N + 24 ≤ δ * σ →
  ∀ τ : ℝ, (∀ E : Set (v080436 (v973332 dep)), ∀ c : ℝ, MeasurableSet E →
    (∀ ω ∈ E, (ω β).1 + (w957165 dep β * (ω β).1 + (ω β).2) / (w957165 dep β + 1) + r*σ ≤ c) →
    w553964 (S.X.C.cell E ⊓ S.X.Ξ β c) ≤ τ * S.X.C.ν.real E) →
  w553964 (S.Z.G.v121055 {t | ∀ β', w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    τ * (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)

theorem priced_tail : Bounds → w093435 → PricedTail := by
  intro scale len p _ ι _ _ dep n a e σ width₀ S I β hβ r δ hr width gap τ₀ priced
  set b := Fintype.card (v973332 dep)
  set P := parameters b n a e σ width₀
  obtain ⟨w484094, w262005, -, w124770, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have w767044 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, w029106, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (v973332 dep → ℕ) := {t | ∀ β', w614340 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (v973332 dep → ℕ) := {t | (∀ β' ≠ β, w614340 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ w614340 p t β}
  have w794317 : ∀ t ∈ H, w614340 p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(w794317 t ht).2, hu.2]
  set V := S.Z.G.v121055 H ⊓ Sub.w884235 (S.Z.ν β ^ (q * h)) ⊥
  have w441061 : V ≤ Sub.w884235 (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have w674590 : V ≤ S.Z.G.v121055 H := inf_le_left
  have w492985 : (S.Z.G.v121055 U).v945542 g ≤ S.Z.G.v121055 U := by
    have := w229621 S.Z.tow404550 β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' w713276 => ?_, ?_⟩
      · simp only [ht' β', w713276, ↓reduceIte, add_zero]
        exact ht.1 β' w713276
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have w107961 : (S.Z.G.v121055 (H ∪ U)).v945542 g ≤ S.Z.G.v121055 (H ∪ U) := by
    have := w229621 S.Z.tow404550 β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, w614340 p t' β' = w614340 p t β' := fun β' w713276 => by
        simp only [ht' β', w713276, ↓reduceIte, add_zero]
      have top : w614340 p t' β = w614340 p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : w614340 p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | w713276
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(w794317 t ht).1], hlt⟩
          · rw [other β' w713276]
            exact ht β'
        · exact Or.inr ⟨fun β' w713276 => (other β' w713276).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' w713276 => (other β' w713276).symm ▸ ht.1 β' w713276, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : w553964 V = w553964 ((V.v945542 F).v945542 (S.Z.G.v780494 H)) :=
    w877779 hdisj w492985 w107961 w029106 w674590 w441061
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set w461455 := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.w682062 ∩ {ω : v080436 (v973332 dep) | a₀ ≤ (ω β).1}
  set w277572 := P.w682062 ∩ {ω : v080436 (v973332 dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : v080436 (v973332 dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have w844054 : MeasurableSet (P.w682062 : Set (v080436 (v973332 dep))) := P.w041753
  have w579957 : MeasurableSet (P.w178482 : Set (v080436 (v973332 dep))) := P.w352401
  have w575652 : MeasurableSet (P.w207015 : Set (v080436 (v973332 dep))) := P.w450023
  have w646542 : MeasurableSet {ω : v080436 (v973332 dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have w597002 : MeasurableSet E := w844054.inter w646542
  have my := P.w880542 (B := v973332 dep)
  have w008352 : ∀ β', Measurable fun ω : v080436 (v973332 dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have w396022 : MeasurableSet w277572 :=
    w844054.inter (w750709 fun β' => (w008352 β').sub_const _ measurableSet_Icc)
  have w621811 : ∀ τ : v973332 dep → ℝ,
      MeasurableSet (P.w682062 ∩ {ω : v080436 (v973332 dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => w844054.inter (w750709 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((w008352 β').sub_const _)) measurable_const)
  have w377402 : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have w282242 : P.w682062 ⊆ (P.w178482 : Set (v080436 (v973332 dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have w802460 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.w872841 w597002 w579957 (LE.le.eventuallySubset (Set.inter_subset_left.trans w282242))
  set W := V.v945542 F
  set w117843 := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift w461455 := by
    refine (Sub.w316784 _ w674590).trans (S.Z.G.w712659 fun t ht => hf t a' ?_)
    linarith [(w794317 t ht).2]
  have w445303 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine w416304 f w441061 fun i hi => ?_
    refine (Sub.w316784 _ w674590).trans ((w229621 S.Z.tow404550 β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        w614340 p t' β' = w614340 p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.v796781 fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.w872841 (w621811 _) w597002
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, w478944.y] at h₁
    have h₂ := (w794317 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have w900911 : S.X.v436134 P ≤ S.X.C.cell P.w207015ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.w816944 _ _ w575652.compl w377402]
    refine S.X.C.w872841 (w579957.diff w844054) (w575652.compl.union w377402)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra w399353
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at w399353
    exact hω.2 ⟨w399353.1, fun β' => ⟨(hω.1 β').2, w399353.2 β'⟩⟩
  have keep : w461455 = w461455 ⊓ S.X.C.cell P.w207015 ⊔ w461455 ⊓ S.X.C.cell P.w207015ᶜ :=
    S.X.w402734 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (w750709 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (w461455 ⊓ S.X.M P ⊔ S.X.v436134 P)
  have w187120 : Q ≤ S.X.M P := inf_le_left.trans w802460
  have w609964 : w553964 Q ≤ w553964 (S.X.C.cell E ⊓ w461455) + w553964 (S.X.C.cell T) :=
    w870226 (S.X.C.w966704 w575652) keep
      (S.X.C.w872841 w597002 w575652 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left w900911)
  have w790473 : w553964 (S.X.C.cell T) = (w733344 (w957165 dep) (σ ^ 2)).real T := by
    rw [← w322504.w230914, S.X.C.w950659 T w377402, S.X.law]
  have w454247 : S.X.C.cell E ⊓ w461455 ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans w802460))))
      ((inf_le_inf_right _
        (S.X.C.w872841 w597002 w646542 (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have w683426 : w553964 W - w553964 (W ⊓ w117843) ≤ (w733344 (w957165 dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have w447747 : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf w445303 hWY
      rwa [← S.Z.L.w895121 w461455, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := w863387 W w117843
    have m₂ := w863387 (S.Z.L.lift Q) w117843
    have m₃ := w168669 (sup_le_sup_right w447747 w117843)
    have m₄ := w168669 (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ w117843)
    have w825593 := (len p (v973332 dep) (w957165 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tow207321 P S.Z.G
      (w614340 p) S.Z.L Q (Q ⊓ Ξ) w187120).2 inf_le_left
    have w321962 := w168669 w454247
    linarith
  have w274230 : w553964 (w117843 ⊓ S.Z.G.v121055 H) ≤
      τ₀ * (w733344 (w957165 dep) (σ ^ 2)).real w277572 + 1 / (4 * σ) := by
    have w815617 : S.Z.G.v121055 H ≤ S.Z.L.lift (S.X.C.cell w277572) := by
      refine S.Z.G.v796781 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.w872841
        (w621811 _) w396022 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have w601332 : S.X.v436134 P ≤ S.X.C.cell w277572ᶜ :=
      S.X.C.w872841 (w579957.diff w844054) w396022.compl (LE.le.eventuallySubset fun ω hω w399353 => hω.2 w399353.1)
    set S₂ := S.X.C.cell w277572 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.v436134 P) with hS₂
    have h₁ : w117843 ⊓ S.Z.G.v121055 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.w895121]
      exact le_inf (inf_le_right.trans w815617) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : w553964 S₂ ≤ w553964 (S.X.C.cell w277572 ⊓ Ξ) + w553964 (⊥ : S.Ω.Sub Unit) :=
      w870226 (S.X.C.w966704 w396022) (S.X.w990904 β _ w277572 w396022) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (w601332.trans (le_sup_right.trans le_sup_left)))
    rw [w629957, add_zero] at h₃
    have h₄ := priced w277572 (a₀ + a') w396022
      fun ω hω => by
      obtain ⟨w073579, hy⟩ := hω
      have w928946 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, w478944.y, Set.mem_Icc] at w928946
      have w573381 := (w073579.1 β).2
      simp only [w340883] at w573381
      have w513829 : (w957165 dep β : ℝ) = β.1.2 := rfl
      rw [w513829]
      have w632629 : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - r * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      change 4 * P.Δ + P.N + 24 ≤ δ * σ at gap
      have p₁ : 0 ≤ n*a*σ - (β.1.2+1)*(r+δ)*σ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right width hσ.le)
      have p₂ : 0 ≤ (β.1.2:ℝ) * (δ*σ - 2 * P.Δ - h - 15) :=
        mul_nonneg w632629 (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ δ*σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have h₅ := w168669 h₁
    have h₆ := w847496 (S₂ ⊓ S.X.v436134 P)
    have h₇ := w168669 (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := w168669 (inf_comm (S.X.C.cell w277572) Ξ ▸ le_rfl : S.X.C.cell w277572 ⊓ Ξ ≤ S.X.C.cell w277572 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := w193360 (S.Z.G.v780494 H) W
  have e₂ := w193360 (S.Z.G.v780494 H) (W ⊓ w117843)
  have e₃ := w168669 (inf_le_inf_right (Sub.w884235 (S.Z.G.v780494 H) ⊥) (inf_le_left : W ⊓ w117843 ≤ W))
  have e₄ : (W ⊓ w117843).v945542 (S.Z.G.v780494 H) ≤ w117843 ⊓ S.Z.G.v121055 H :=
    le_inf ((Sub.w316784 _ inf_le_right).trans
      (w841902 (S.Z.L.w582376 _ (S.X.w990904 β _)) H)) (Sub.w316784 _ le_top)
  have e₅ := w168669 e₄
  have e₆ := w847496 (W ⊓ w117843 ⊓ Sub.w884235 (S.Z.G.v780494 H) ⊥)
  rw [step₁]
  linarith

theorem depth_tail : Bounds → w093435 → DepthTail := by
  intro scale len p _ ι _ _ dep n a e σ width₀ S I β hβ r δ hr width gap
  refine priced_tail scale len p ι dep n a e σ S I β hβ r δ hr width gap _ ?_
  intro E c hE h
  have hb : (1:ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  obtain ⟨hΔ,hN,_,hσ,_⟩ := scale _ n a e σ _ S.sizes rfl
  have hp : 0 < σ := by linarith
  have price := S.X.tail β E c (r*σ) hE (mul_nonneg hr hp.le) h
  rwa [show -(r*σ)^2/(4*σ^2) = -r^2/4 by field_simp] at price

theorem tails : TailStep := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  have ha := S.sizes.tail.1
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  refine depth_tail scale len p ι dep n a e σ S I β hβ (a-1/100) (1/100)
    (by linarith only [ha]) ?_ ?_
  · rw [sub_add_cancel]
    exact mul_le_mul_of_nonneg_right hn (by linarith only [ha])
  · rw [one_div, inv_mul_eq_div]
    exact S.sizes.gap rfl

end ErdosWoods.Three.Volume.Two
