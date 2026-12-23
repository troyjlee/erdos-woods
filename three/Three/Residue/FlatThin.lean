import Three.Residue.FlatProject
import P.M26407
import P.M36795
import P.M61418

/-!
# The thinning operator distributes exactly on independent summands

We use the disjoint-coordinate reductions of P.M61418 and P.M26407
and replace the bound at the intermediate projection by equality.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w114564
open scoped NNReal BigOperators
variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Γ Δ : Type}
  {I J : Finset v642603}

open private w357961.w080701.w037871 w357961.w080701.w406324.g from P.M26407

theorem coordinates_thin (hd : Disjoint I J) {u₁ w188269 : W.M.F} (h₁ : w964890 I u₁) (h₂ : w964890 J w188269) (θ : ℝ≥0)
    (n₁ : w521195 u₁) (n₁' : w521195 (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I))) :
    (w831599 (w886509 (I ∪ J)) ((u₁ ⊞₂ w188269) ⊞₂ θ • w457746 W (I ∪ J))) =
        (w831599 (w886509 I) (u₁ ⊞₂ θ • w457746 W I) ⊞₂ w831599 (w886509 J) (w188269 ⊞₂ θ • w457746 W J)) := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  have on : ∀ {I : Finset v642603} {u : W.M.F}, w964890 I u → w964890 I (u ⊞₂ θ • w457746 W I) := fun {I _} hu =>
    (w070183 I).1.box _ hu _ ((w070183 I).1.smul θ _ (w732726 I))
  have loc := (w824000 I).1
  rw [w623700 hd h₁ h₂, w542026 (w407658 I J) (w810160 I J)]
  exact product_projection_sq hd (w866709 I) (w866709 J) (on h₁) (on h₂)
    (w524001 (w616543 I) ⟨w386961 loc, (w866599 loc).w590214 loc⟩ ⟨w555029 I, I, w732726 I⟩ n₁ h₁.w990904 θ).2 n₁'

private theorem basis_thin {B : w036615} {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hB : B.Is T₁) (w512847 : B.w490609 Z) {u₁ w188269 : W.M.F}
    (h₁ : v050344 T₁ u₁) (h₂ : v050344 Z w188269) (θ : ℝ≥0) (n₁ : w521195 u₁) (n₁' : w521195 (v036057 W θ u₁)) :
    v036057 W θ (u₁ ⊞₂ w188269) = v036057 W θ u₁ ⊞₂ v036057 W θ w188269 := by
  obtain ⟨A, hA⟩ := (w512847.1.w205776 B.g⁻¹).w086469
  have w511153 : v187697 B.I ≤ Setoid.ker (w205776 B.g⁻¹ Z) := by
    rw [← v973332.w529775 B.g.1, w651897, ← v973332.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact w512847.2
  have w123209 : w964890 B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have w442274 : w964890 (A \ B.I) (B.g⁻¹ • w188269) :=
    (h₂.smul B.g⁻¹).w658189 (w736670.2 ((w183232 A B.I).le.trans (sup_le hA w511153)))
  have p₁ := h₁.w982659 hB.v807956
  have p₂ := h₂.w982659 w512847.1
  have p : w406324 (u₁ ⊞₂ w188269) := v050344.w982659 ((w140289 _).1.box _ (h₁.mono (w894829.w918754 T₁ Z)) _
    (h₂.mono (w894829.w240671 T₁ Z))) (hB.v807956.v908891 w512847.1)
  have on : w964890 (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • w188269) := (w070183 _).1.box
    _ (w123209.mono Finset.subset_union_left) _ (w442274.mono Finset.subset_union_right)
  have key := coordinates_thin Finset.disjoint_sdiff w123209 w442274 θ (n₁.g _)
    (by rw [← w357961.w080701.w037871 (w357961.w080701.w406324.g p₁ _) w123209, ← w918049 _ p₁]; exact n₁'.g _)
  apply MulAction.injective B.g⁻¹
  rwa [← w357961.w080701.w037871 (w497732 B.g⁻¹ u₁ w188269 ▸ w357961.w080701.w406324.g p B.g⁻¹) on, ← w357961.w080701.w037871 (w357961.w080701.w406324.g p₁ _) w123209, ← w357961.w080701.w037871 (w357961.w080701.w406324.g p₂ _) w442274, ← w497732,
    ← w918049 _ p, ← w918049 _ p₁, ← w918049 _ p₂, ← w497732] at key

theorem independent_thin [Fintype Γ] {T₁ : w131897 → Γ} {Z : w131897 → Δ} (hT : w369767 T₁) (h : Indep T₁ Z) {u₁ w188269 : W.M.F}
    (h₁ : v050344 T₁ u₁) (h₂ : v050344 Z w188269) (θ : ℝ≥0) (n₁ : w521195 u₁) (n₁' : w521195 (v036057 W θ u₁)) :
    v036057 W θ (u₁ ⊞₂ w188269) = v036057 W θ u₁ ⊞₂ v036057 W θ w188269 := by
  obtain ⟨B, hB, w512847⟩ := hT.w503276 h
  exact basis_thin hB w512847 h₁ h₂ θ n₁ n₁'

end ErdosWoods.Three.Residue
