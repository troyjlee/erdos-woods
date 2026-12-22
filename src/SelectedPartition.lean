import OAI.NumberTheory.Beal.Band
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Half-open panels subordinate to finitely many frequency cuts

All cuts are enforced at once, including any additional endpoints in
the base interval. The cover includes every left endpoint and omits
every right endpoint as in the definition of a spectral band.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open OAI.NumberTheory.Beal Finset
open scoped Classical

/-- No cut lies strictly inside a panel. -/
def Clean (C : Finset ℝ) (I : Band) : Prop :=
  ∀ c ∈ C, c ≤ I.lo ∨ I.hi ≤ c

structure Division (B : Band) (C : Finset ℝ) where
  parts : Finset Band
  under : ∀ I ∈ parts, I ≤ B
  apart : ∀ I ∈ parts, ∀ J ∈ parts, I ≠ J → Disjoint (I : Set ℝ) (J : Set ℝ)
  cover : ∀ u ∈ B, ∃ I ∈ parts, u ∈ I
  clean : ∀ I ∈ parts, Clean C I

variable {C : Finset ℝ} {B I : Band}

theorem Clean.test (h : Clean C I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    {c : ℝ} (hc : c ∈ C) : c ≤ x ↔ c ≤ y := by
  rcases h c hc with l|r
  · exact iff_of_true (l.trans hx.1) (l.trans hy.1)
  · exact iff_of_false (hx.2.trans_le r).not_ge (hy.2.trans_le r).not_ge

theorem Clean.segment (h : Clean C I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) :
    x ∈ Set.Ico a b ↔ y ∈ Set.Ico a b := by
  simp only [Set.mem_Ico,← not_le]
  exact and_congr (h.test hx hy ha) (not_congr (h.test hx hy hb))

private def piece (B : Band) (x : ℝ × ℝ) : Band :=
  if h : 0 < x.1 ∧ x.1 < x.2 then ⟨x.1,x.2,h.1,h.2⟩ else B

def Exact (Y : Division B C) : Prop :=
  ∀ I ∈ Y.parts, I.lo ∈ insert B.lo (insert B.hi C) ∧ I.hi ∈ insert B.lo (insert B.hi C)

/-- The finite family of consecutive endpoint pairs meeting the base. -/
theorem exists_exact (B : Band) (C : Finset ℝ) : ∃ Y : Division B C, Exact Y := by
  let S := insert B.lo (insert B.hi C)
  let T := ((S ×ˢ S).image (piece B)).filter fun I =>
    I ≤ B ∧ I.lo ∈ S ∧ I.hi ∈ S ∧ Clean S I
  refine ⟨⟨T,fun _ h => (mem_filter.mp h).2.1,?_,?_,?_⟩,?_⟩
  · intro I hi J hj ne
    obtain ⟨_,_,hia,hib,hI⟩ := mem_filter.mp hi
    obtain ⟨_,_,hja,hjb,hJ⟩ := mem_filter.mp hj
    apply Set.disjoint_left.mpr
    intro u hu hv
    apply ne
    have ha := (hI.test hu I.lo_mem hja).mp hv.1
    have hb := (hJ.test hv J.lo_mem hia).mp hu.1
    have hn : I.lo = J.lo := le_antisymm hb ha
    have h₁ := (hI _ hjb).resolve_left (fun hh => hv.2.not_ge (hh.trans hu.1))
    have h₂ := (hJ _ hib).resolve_left (fun hh => hu.2.not_ge (hh.trans hv.1))
    exact Band.ext hn (le_antisymm h₁ h₂)
  · intro u hu
    let U := S.filter (· ≤ u)
    let V := S.filter (u < ·)
    have h₁ : B.lo ∈ U := mem_filter.mpr ⟨by simp [S],hu.1⟩
    have h₂ : B.hi ∈ V := mem_filter.mpr ⟨by simp [S],hu.2⟩
    let a := U.max' ⟨_,h₁⟩
    let b := V.min' ⟨_,h₂⟩
    obtain ⟨ha,hal⟩ := mem_filter.mp (show a ∈ U from U.max'_mem _)
    obtain ⟨hb,hbl⟩ := mem_filter.mp (show b ∈ V from V.min'_mem _)
    have hl : B.lo ≤ a := le_max' _ _ h₁
    have hr : b ≤ B.hi := min'_le _ _ h₂
    have hp : 0 < a := B.pos.trans_le hl
    have ht : a < b := hal.trans_lt hbl
    let I : Band := ⟨a,b,hp,ht⟩
    refine ⟨I,mem_filter.mpr ⟨?_, Band.le_iff.mpr ⟨hl,hr⟩,ha,hb,?_⟩, hal,hbl⟩
    · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
        dite_eq_left (show 0 < a ∧ a < b from ⟨hp,ht⟩)⟩
    · intro c hc
      rcases le_or_gt c u with h|h
      · exact .inl (le_max' U c (mem_filter.mpr ⟨hc,h⟩))
      · exact .inr (min'_le V c (mem_filter.mpr ⟨hc,h⟩))
  · intro I hi c hc
    exact (mem_filter.mp hi).2.2.2.2 c (by simp [S,hc])
  · intro I hi
    exact ⟨(mem_filter.mp hi).2.2.1,(mem_filter.mp hi).2.2.2.1⟩

theorem exists_division (B : Band) (C : Finset ℝ) : Nonempty (Division B C) :=
  ⟨(exists_exact B C).choose⟩

def division (B : Band) (C : Finset ℝ) := (exists_exact B C).choose

theorem division_exact (B : Band) (C : Finset ℝ) : Exact (division B C) :=
  (exists_exact B C).choose_spec

end ErdosWoods.Comparison.Orders.Haar
