import Three.Residue.Exposed
import Three.Residue.HeightLaw
import P.M33960
import Three.Residue.MeasureBand

/-!
# Exact band discrepancy on the same spaces as the arithmetic residues

Adapted from Project 11, P.M33960, P.M62188 and P.M11504 (Apache License 2.0).
The same simultaneous construction witnesses both the reference
profile and our sharper estimate.
-/

set_option autoImplicit false
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

open private w538123 from P.M33960

/-- Exact comparison before replacing the covariance matrix by a constant. -/
theorem discrepancy_gram [W.IsDense] {D : v873289 W} (S : w911996 D)
    {γ γ' : ℝ → ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → w131897 → ZMod (p ^ n)} (hγ : w727035 p γ) (hγ' : w727035 p γ')
    (hE : w369767 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0)
    {c : ℝ} (hc : w629832 p γ γ' ≤ c) :
    dist (S.v248192 γ n E a) (S.v248192 γ' n E a) ^ 2 ≤
      ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n c x y * a y := by
  have gram : ∀ x y, w075803.v376252 σ n (w629832 p γ γ') x y =
      w075803.v376252 σ n (w025060 p γ γ) x y + w075803.v376252 σ n (w025060 p γ' γ') x y -
      2 * w075803.v376252 σ n (w025060 p γ γ') x y := fun x y => by
    simp only [w075803.v376252, w978063 hγ.1 hγ'.1]
    split_ifs <;> ring
  calc dist (S.v248192 γ n E a) (S.v248192 γ' n E a) ^ 2
      = ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n (w629832 p γ γ') x y * a y := by
        rw [v758105, ← w206583, ← w206583, w538123 S hγ hγ hE, w538123 S hγ' hγ' hE, w538123 S hγ hγ' hE]
        simp only [gram, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (a x).coe_nonneg) (a y).coe_nonneg
      unfold w075803.v376252
      split_ifs
      · exact mul_le_mul_of_nonneg_left hc (by positivity)
      · exact le_rfl

def MeasuredBand (𝒥 : w090445 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, w247121 η l ⊆ v383305 p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, v579514 η l ≤ lam) → ∃ ζ : w075803.w745122 W n,
    w075803.w216828 ζ (w262536 η Λ) (w207313 η Λ) lam ∧ v307400 ζ (w262536 η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      w369767 (fun ω α => E α ω) →
      GaussianMid (ζ E a) (w075803.w158275 𝒥 E a) ∧
      GaussianGap (ζ E a) (w075803.w158275 𝒥 E a) ∧
      dist (ζ E a) (w075803.w158275 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * (Λ.card * (9 / 64 * η ^ 3 * lam ^ 2)) ∧
      dist (ζ E a) (w075803.w158275 𝒥 E a) ^ 2 ≤
        ∑ x, ∑ y, (a x : ℝ) * w075803.v376252 σ n (Λ.card * (9 / 64 * η ^ 3 * lam ^ 2)) x y * a y


end w357961.w560388
namespace w439130.E.w999802
open w357961 w357961.w560388 w903466 w080701

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
open private w719260 w046730 w643579 w685911 w454359 w558384 w870307 from P.M62188

open Classical in
private theorem measured [W.IsDense] {D : v873289 W} (S : w911996 D) (h : w695525.w733118 p η Λ)
    (L : ∀ l : Λ, w057328 D η l) (𝒥 : w090445 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    MeasuredBand 𝒥 := by
  intro w713276 hI lam hl
  have ok := w046730 h w713276 hI hl
  obtain ⟨w927159, w394330, -⟩ := w311936 h hl
  have w305471 := linear_steps h hl
  have zeta := S.w870895 (n := n) ok.pf ok.le
  have exact := S.exact w685911 (w454359 hI) ok n
  rw [w643579, w927159] at zeta exact
  rw [w394330] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (w551233.w185481 j.2 hE)).symm
  have steps : w727035 p (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) := w727035.v078602 fun l hl => (w516697 (hI l hl)).smul _
  rw [S.w280015 hI 𝒥 link hE a]
  exact ⟨S.extrapolate ok.pf steps (mesh_le_identity h) hE a, S.gaussianGap ok.pf steps (mesh_le_identity h) hE a,
    (S.w343521 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left w305471 (by positivity)),
    discrepancy_gram S ok.pf steps hE a w305471⟩

private theorem transfer (c : Core W) {𝒥 : w090445 c.W' n η Λ} (h : MeasuredBand 𝒥) {w864376 : w090445 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → w131897 → ZMod (p ^ n)) a, w864376.comb E a = c.v133105 (𝒥.comb E a)) :
    MeasuredBand w864376 := by
  intro w713276 hI lam hl
  obtain ⟨ζ, zeta, exact, w305471⟩ := h w713276 hI lam hl
  refine ⟨w843581 c ζ, w097463 c zeta, exact.v133105 c, fun E a hE => ?_⟩
  have w158275 : w075803.w158275 w864376 E a = c.v133105 (w075803.w158275 𝒥 E a) := e _ _
  rw [w158275]
  exact ⟨GaussianMid.image c _ _ (w305471 E a hE).1, GaussianGap.image c _ _ (w305471 E a hE).2.1,
    (congrArg (· ^ 2) (c.w188693.dist_eq _ _)).trans_le (w305471 E a hE).2.2.1,
    (congrArg (· ^ 2) (c.w188693.dist_eq _ _)).trans_le (w305471 E a hE).2.2.2⟩

open Classical in
theorem measuredGrid (W : w630197 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : w090445 W n η Λ, (𝒥.w576916 ∧ w071719 𝒥 ∧ MeasuredBand 𝒥) ∧ ∀ l : Λ, ∃ S : w379801 W n l η, w875686 S ∧ ∀ (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.v133105 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := w483252 (w682168 p) W
  obtain ⟨D⟩ := w480219 (W := c.W')
  obtain ⟨S⟩ := w187355 D hp
  have h : ∀ l ∈ Λ, w080701.w478944 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, w057328 D η l := fun l => (w481693 (h l l.2)).some
  choose T hT using fun l : Λ => w303233 (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := w362210 h hd T hp ⟨h0, h4⟩
  obtain ⟨w864376, hK', e'⟩ := c.w140537 𝒥 hK
  have ex : w071719 𝒥 := w558384 S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  have measured' : MeasuredBand 𝒥 := measured S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨w864376, ⟨hK', w870307 c ex e', transfer c measured' e'⟩, fun l => ⟨⟨c.W', c.φ, c.w553964 Unit, c.g, c.F, w719260 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.v133105 (e l j E hE))⟩⟩

end w439130.E.w999802

namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w560388 w903466

abbrev MeasuredLevel {A : v746865} (d : v622112 A) (b C : ℕ) (J t : ℝ) : Prop :=
  w181769.SingleResidues d (fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥 ∧ MeasuredBand 𝒥) 2 10 2 b C J t

end ErdosWoods.Three.Residue
