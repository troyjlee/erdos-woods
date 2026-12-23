import Three.Volume.Profile

/-!
# Retaining one quarter of the box after all translations

Adapted from Project 11, P.M43350. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 w478944 w207321 w957165 w733344)
open w357961.w560388.w846893 (v973332)
open private w045199 w546481 from P.M43350

theorem Chart.gross {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {n : ℕ} {a e σ : ℝ} {width₀ : ℝ × ℝ} (S : Chart p dep n a e σ width₀) :
    let P := parameters (Fintype.card (v973332 dep)) n a e σ width₀
    (w733344 (w957165 dep) (σ^2)).real (P.w682062 ∩
      {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ})
      ≤ w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
  intro P
  set E := P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.w880542 (B := v973332 dep)
    refine P.w041753.inter ?_
    measurability
  have w749297 : (w733344 (w957165 dep) (σ ^ 2)).real E ≤ w553964 (S.Z.L.lift (S.X.C.cell E)) := by
    have w530496 : E ∩ P.w178482 = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have w461796 : E ∩ (P.w178482 \ P.w682062) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : w553964 (S.X.C.cell E) = (w733344 (w957165 dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.w950659 E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [w207321.M, w207321.v436134, ← S.X.C.w391559 _ _ hE P.w352401,
      ← S.X.C.w391559 _ _ hE (P.w352401.diff P.w041753), w530496, w461796,
      S.X.C.w476128, w629957, sub_zero, cell] at len
    linarith
  refine w749297.trans (w168669 ((S.Z.L.lift_le _ hE).trans (S.Z.G.w020777 ?_)))
  rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
  have w305471 := abs_le.1 (hd β)
  have w686399 := hω β
  constructor <;> linarith

theorem retain : RetentionStep := by
  intro _ box block p _ ι _ _ dep n a e σ S hx
  unfold TailBudget at hx
  unfold Chart.retains
  dsimp only
  set P := parameters (Fintype.card (v973332 dep)) n a e σ
  obtain ⟨v, w573381, w357609, w421000, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ w573381
    have : 0 ≤ quarter dep n a e := by
      unfold quarter
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
    linarith
  have w627466 : v ≤ w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) :=
    w357609.trans S.gross
  let V : Finset (v973332 dep) → S.Z.N.Sub Unit := fun I => S.Z.G.v121055 {t | ∀ β',
    w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1/100) ^ 2 / 4) * (Real.exp (1/2) * v) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      w553964 (V I ⊓ Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (w421000 rfl I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (w045199 V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => w546481 S.Z.tow404550 _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have w343892 : w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (v973332 dep) * c := by
    have w205863 : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.w020777 fun t ht _ β' => ?_
      simpa using ht β'
    refine (w168669 (inf_le_inf_right _ w205863)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hb : (0 : ℝ) ≤ Fintype.card (v973332 dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (v973332 dep) : ℝ) * (Real.exp (-(a - 1/100) ^ 2 / 4) * (Real.exp (1/2) * v)) ≤ 3 * v / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (v973332 dep) : ℝ) *
      (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (v973332 dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (v973332 dep) : ℝ) * c ≤
      3 * v / 4 + 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (v973332 dep) : ℝ) * (1 / σ) = Fintype.card (v973332 dep) / σ := by ring
    have e₂ : (Fintype.card (v973332 dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (v973332 dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (v973332 dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end ErdosWoods.Three.Volume.Two
