import Three.Simplex.Zone
import Three.Volume.Paper

/-!
# Lower polynomial test for the two-scale chart

Adapted from Project 11, P.M68730. The auxiliary lemmas from that
module apply unchanged. For the full set of indices we subtract the
allowance for every coordinate from the sum. For a nonempty proper
subset we can subtract at least one allowance, which suffices at the
larger threshold because there are at most sixteen coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
noncomputable section
namespace ErdosWoods.Three.Simplex
open Volume Volume.Two
open w357961.w560388.w779380 (w646443)
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388 (w689164)
open w357961.w560388.w846893 (w240864)
open w357961.w560388.w846893 (v174850 v973332 w935783 w502878)
open w357961.w560388.w779380 (w756867 v834982)
open private w418289 from P.M68730

def SumLower : Prop := EveryChart fun p _ ι _ _ dep _ _ e σ _ S b P => b ≤ 16 → ∀ (D : Finset (v973332 dep)) (cuts : List (Finset ι × ℝ)),
  (∀ t ∈ lattice p P D 0, ∀ d ∈ cuts, w404436 p (w502878 d.1) t ≤ d.2*e*P.N) →
  ∀ v, retains S D v → ∀ z T (x : ℝ) (K : w689164 (w667447 ι (ι → ℤ))),
  T.Nonempty → (17/16-1)*e ≤ x → (T = Finset.univ ∨ 199/100*e ≤ x) → K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (loosen dep e) ⊓ jets z (17/16) e cuts) →
  v - (w756867 K + 1) * (5 * b / σ) ≤
    w919496.rel (w185648 S.X.tow207321 P (.t z T x)) (K.eval (w185648 S.X.tow207321 P))

def SumLowerStep : Prop := Bounds → w556306 → w093435 → Movement → w239211 → FirstLift → WordLift →
  Coefficients → SumLower


theorem lower : SumLowerStep := by
  intro scale _ len w278090 res w305471 word w061424 p _ ι _ _ dep n a e σ width₀ S hb16 D cuts on_lattice v kernel z T x K hT hx hpart hK w629422
  set P := parameters (Fintype.card (v973332 dep)) n a e σ width₀
  obtain ⟨hΔ, hN, heN, w124770, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (v973332 dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.tolerance
  have w595136 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have w233372 : 3 * (Fintype.card (v973332 dep) : ℝ) ≤ 2 * Fintype.card (v973332 dep) * P.Δ := by nlinarith
  have w317431 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (v973332 dep → ℕ) := lattice p P D 0
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.v452872
  set U := Z.G.v121055 H ⊓ Sub.w884235 f C
  have hsum : ∀ t ∈ H, ∑ β, w614340 p t β ≤ Fintype.card (v973332 dep) * (17/16 * P.Δ - 6) :=
      fun t ht => by
    have total : (∑ i, (w614340 p t i - (0 : v973332 dep → ℝ) i)) ≤
        Fintype.card (v973332 dep) * (17/16*P.Δ - 3 - 3) := ht.2
    simp only [Pi.zero_apply,sub_zero] at total
    linarith only [total]
  obtain ⟨ρ⟩ := res p ι dep Z.tow404550 ⌈P.N⌉₊
  have w800715 : U ≤ Z.G.v121055 {t | w404436 p 1 t ≤ 17/16 * e * P.N} :=
    inf_le_left.trans (Z.G.w020777 fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, w404436, Pi.one_apply, one_mul]
      linarith)
  have w225853 := w061424 p ι dep n a e σ S (17/16) cuts ρ z K U hK w629422 w800715
    (fun d hd => inf_le_left.trans (Z.G.w020777 fun t ht _ => on_lattice t ht d hd))
    ((Sub.w702029 f _ _).2 inf_le_right)
  have w968821 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      have a := (local_bounds (z := w614340 p t) (D := D) (c := 3) (h := 0) (P := P) ht (by linarith) (by norm_num) β).2
      simp only [Pi.zero_apply,sub_zero] at a
      linarith [a]) inf_le_left fun t ht => w225853 _ (by
      rw [w560388.w779380.w403251.w748904]
      have := hsum t ht
      change ∑ β, w614340 p t β < _
      linarith)
  have w046396 : v - 3 / 2 * (Fintype.card (v973332 dep) : ℝ) / σ ≤
      w553964 (Z.G.v121055 H) - w553964 (Z.G.v121055 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel
  have w102701 : (Z.G.v121055 H).v945542 f ≤ Z.L.lift (w185648 S.X.tow207321 P (.t z T x)) := by
    refine le_trans ?_ (w305471 p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (w904066.w316784 f (Z.G.w020777 fun t ht _ => ?_))
    set L := v834982 dep T
    have sub : ∑ i ∈ L, w614340 p t i ≤ ∑ i, w614340 p t i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun _ _ _ => by
        unfold w614340; positivity
    have bound := sub.trans (hsum t ht)
    change ∑ i ∈ L, (w614340 p t i - P.Δ + 6) ≤ x * P.N
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    rcases hpart with all|wide
    · have eq : L = Finset.univ := by simp [L,all,v834982]
      rw [eq, Finset.card_univ]
      linarith only [hsum t ht,heN,hb,mul_le_mul_of_nonneg_right hx w595136.le]
    · obtain ⟨i,hi⟩ := hT
      have card : 1 ≤ (L.card:ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (show L.Nonempty from
          ⟨⟨(i,0),(S.depth i).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
      have enough : 0 ≤ P.Δ-6 := by linarith
      linarith only [bound,heN,mul_le_mul_of_nonneg_right wide w595136.le,
        mul_le_mul_of_nonneg_right card enough,mul_nonneg (zero_le_one.trans hb) enough,enough,hb]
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

theorem test : SumLower := by
  have fixed := move bounds
  have one := first_lift bounds w227058 w923424 w837317 fixed
  have lifted := word bounds w923424 fixed one
  exact lower bounds w227058 w923424 fixed w295783 one lifted (coefficients bounds fixed)

end ErdosWoods.Three.Simplex
