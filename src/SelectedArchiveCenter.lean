import SelectedArchiveShort
/-! # Normalize the current bands by their leaf frequencies -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Active
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration
open ErdosWoods.Comparison.Orders.Tree ErdosWoods.Comparison.Orders.Tree.Archive Cone WindowPrice
open scoped Classical BigOperators

variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {L : Shape} {κ e η δ Y t : ℝ}
  {X b : Type} [Fintype b] {A : Env X}
  {I : Sector} {q : Direction η L I}

def halfPower (L : Shape) := (2 : ℝ)^L.height

theorem inverse_le (l : L.Leaf) : 1 / L.share l ≤ halfPower L := by
  rw [halfPower,Shape.share,one_div,one_div,inv_pow,inv_inv]
  exact pow_le_pow_right₀ (by norm_num) (L.depth_le l)

theorem scale_pos (l : L.Leaf) : 0 < L.share l := by unfold Shape.share; positivity

def interval (l : L.Leaf) (a : F.Piece) := a.val.scale _ (scale_pos l)

theorem lower_interval (l : L.Leaf) (a : F.Piece) :
    1 / (interval l a).lo ≤ halfPower L := by
  apply le_trans _ (inverse_le l)
  apply one_div_le_one_div_of_le (scale_pos l)
  have h := (Band.le_iff.mp (F.cells.under _ a.property)).1
  rw [F.start] at h
  exact le_mul_of_one_le_right (scale_pos l).le h

theorem apart_interval (l : L.Leaf) (a b : F.Piece) (x : ℝ)
    (h : x ∈ interval l a) (k : x ∈ interval l b) : a=b := by
  refine Subtype.ext (Classical.byContradiction fun e => ?_)
  exact Set.disjoint_left.mp (F.cells.apart _ a.property _ b.property e)
    ((Band.mem_scale ..).mp h) ((Band.mem_scale ..).mp k)

noncomputable def fence (L : Shape) (F : Layout s) : Band where
  lo := 1 / halfPower L
  hi := F.domain.hi
  pos := by unfold halfPower; positivity
  lt := lt_of_le_of_lt (one_div_le_one_div_of_le one_pos
    (show 1 ≤ halfPower L from one_le_pow₀ (by norm_num))) (by
      rw [one_div,inv_one,←F.start]
      exact F.domain.lt)

theorem fenced (l : L.Leaf) (a : F.Piece) : interval l a ≤ fence L F := by
  rw [Band.le_iff]
  refine ⟨?_,?_⟩
  · have h := lower_interval l a
    change 1 / halfPower L ≤ _
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
      (one_div_pos.mpr (interval l a).pos) h
  · have h := (Band.le_iff.mp (F.cells.under _ a.property)).2
    exact (mul_le_of_le_one_left a.val.hi_pos.le
      (show L.share l ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))).trans h

theorem nominal (hk : 0 < κ) (he : 0 ≤ e) (l : L.Leaf) (a : F.Piece) :
    (interval l a).scale κ hk ≤ Circuit.markerBand (a.val.scale κ hk) l he := by
  rw [interval,Circuit.markerBand,Band.scale_scale,Band.scale_scale]
  simp only [mul_comm _ κ]
  rw [Band.le_iff]
  constructor
  · exact mul_le_of_le_one_left (a.val.scale _ (mul_pos hk (scale_pos l))).pos.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr he))
  · exact le_mul_of_one_le_left (a.val.scale _ (mul_pos hk (scale_pos l))).hi_pos.le (one_le_exp_iff.mpr he)

#print axioms fenced
end ErdosWoods.Comparison.Orders.Radicals.Active
