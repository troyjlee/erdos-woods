import Three.Volume.Profile

/-!
# Lower polynomial test for the two-scale chart

Adapted from Project 11, P.M68730. The auxiliary lemmas from that
module apply unchanged. The final argument uses the new chart.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w846893 (v174850 v973332 w935783)
open w357961.w560388.w779380 (w756867 v834982)
open private w418289 from P.M68730

theorem lower : LowerStep := by
  intro scale _ len w278090 res w305471 word kernel w061424 p _ ι _ _ dep n a e σ S z T x K hT hx hK w629422
  set P := parameters (Fintype.card (v973332 dep)) n a e σ
  obtain ⟨hΔ, hN, heN, w124770, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.tolerance
  have w595136 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have w233372 : 3 * (Fintype.card (v973332 dep) : ℝ) ≤ 2 * Fintype.card (v973332 dep) * P.Δ := by nlinarith
  have w317431 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (v973332 dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ w614340 p t β ∧ w614340 p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.v452872
  set U := Z.G.v121055 H ⊓ Sub.w884235 f C
  have hsum : ∀ t ∈ H, ∑ β, w614340 p t β ≤ Fintype.card (v973332 dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (w614340 p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.tow404550 ⌈P.N⌉₊
  have w800715 : U ≤ Z.G.v121055 {t | w404436 p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.w020777 fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, w404436, Pi.one_apply, one_mul]
      linarith)
  have w225853 := w061424 p ι dep n a e σ S ρ z K U hK w629422 w800715 ((Sub.w702029 f _ _).2 inf_le_right)
  have w968821 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => w225853 _ (by
      rw [w560388.w779380.w403251.w748904]
      have := hsum t ht
      change ∑ β, w614340 p t β < _
      linarith)
  have w046396 : quarter dep n a e - 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ ≤
      w553964 (Z.G.v121055 H) - w553964 (Z.G.v121055 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have w102701 : (Z.G.v121055 H).v945542 f ≤ Z.L.lift (w185648 S.X.tow207321 P (.t z T x)) := by
    refine le_trans ?_ (w305471 p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (w904066.w316784 f (Z.G.w020777 fun t ht _ => ?_))
    have hcard : ((v834982 dep T).card : ℝ) ≤ Fintype.card (v973332 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (v834982 dep T)
      (fun β => w614340 p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have w254376 : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx w595136.le
    have : ((v834982 dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (v973332 dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, w174694, -⟩ := w278090 p ι dep n a e σ S
  obtain ⟨⟨w398159, hKM⟩, -, w601594⟩ := word p ι dep n a e σ S K hK
  have w203357 : w185648 S.X.tow207321 P (.t z T x) ≤ S.X.M P := sup_le inf_le_left w174694
  have hlift := (len p (v973332 dep) _ S.Ω Z.N _ _ _ S.X.tow207321 P Z.G _ Z.L _ _ w203357).1
    (hK0.trans le_sup_right) (hK0.trans w398159) hKM
  have hrel : w553964 (Z.G.v121055 H) - w553964 U ≤ w919496.rel ((Z.G.v121055 H).v945542 f) C :=
    w418289 f (Z.G.v121055 H) C
  have w766039 : w919496.rel (Z.L.lift (K.eval (w185648 S.X.tow207321 P))) C ≤
      (w756867 K : ℝ) * (5 * (Fintype.card (v973332 dep) : ℝ) / σ) := w601594
  have hmono := w919496.w473026 w102701 C
  have w631905 := w919496.w668624 (Z.L.lift (w185648 S.X.tow207321 P (.t z T x)))
    (Z.L.lift (K.eval (w185648 S.X.tow207321 P))) C
  have habs : -(1 / (4 * σ)) ≤
      w919496.rel (w185648 S.X.tow207321 P (.t z T x)) (K.eval (w185648 S.X.tow207321 P)) -
      w919496.rel (Z.L.lift (w185648 S.X.tow207321 P (.t z T x)))
        (Z.L.lift (K.eval (w185648 S.X.tow207321 P))) :=
    (abs_le.1 hlift.1).1
  have w032394 : 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (v973332 dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((w756867 K : ℝ) + 1) * (5 * (Fintype.card (v973332 dep) : ℝ) / σ) =
      (w756867 K : ℝ) * (5 * Fintype.card (v973332 dep) / σ) + 5 * Fintype.card (v973332 dep) / σ := by ring
  linarith

end ErdosWoods.Three.Volume.Two
