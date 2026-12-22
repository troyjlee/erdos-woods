import SpectralAveraged

/-!
# Summing the marked archimedean contribution over the two columns
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open ErdosWoods.Comparison.Orders.Symmetric (J rank pivotSq)

def markArchValue (i : Slot) := archHeight (r.z ^ i.k) (r.mark i)

theorem marked_piece (hq : q.Primitive) (hs : 2^s.cut*q.a ≤ q.b) (g : Gal(E/ℚ)) (I : F.Piece) :
    Settings.markTerm r F (g,I) * I.val.width =
      (F.main (r.col g,I):ℝ) * I.val.width * (F.mark (r.col g,I)).elim 0 r.markArchValue := by
  let a : F.Label := (r.col g,I)
  by_cases hx : F.mark a = none
  · have he : F.main a = 0 := by
      rw [Layout.mark] at hx
      rw [Layout.main,Haar.order_lookup,hx]
      rfl
    change (F.main a:ℝ) * Settings.normalized r F (g,I) * I.val.width = (F.main a:ℝ) * _ * _
    simp [he]
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hx
  have hit := Haar.lookup_some.mp hi
  have hh : r.image (r.cls F (g,I)) = r.globalMatrix i g := by
    rw [r.image_eq]
    change (algebraMap (𝓞 E) E).mapMatrix (Relative.constants (r.sheetRows F a) g) = _
    rw [sheetRows,hi]
    rfl
  have h : Settings.normalized r F (g,I) = r.markArchValue i := by
    rw [Settings.normalized,hh,r.global_arch _ _ (r.mark_ne hq hs hit.1),
      markArchValue,hit.2.1]
  change (F.main a:ℝ) * Settings.normalized r F (g,I) * I.val.width = (F.main a:ℝ) * _ * (F.mark a).elim 0 _
  rw [h,hi,mul_right_comm]
  rfl

def archCost (s : Size) :=
  ∑ b, ∑ i ∈ slots s b, (i.mass s:ℝ) * r.markArchValue i

def totalOn (F : Layout s) (f : Board E F → ℝ) :=
  ∑ g : Gal(E/ℚ), F.average (fun I => f (g,I))

variable [IsGalois ℚ E]
theorem marked_total (hq : q.Primitive) (hs : 2^s.cut*q.a ≤ q.b) :
    totalOn F (Settings.markTerm r F) = r.lifts.degree * r.archCost s := by
  let f (b : Bool) := ∑ I : F.Piece, (F.main (b,I):ℝ) * I.val.width *
    (F.mark (b,I)).elim 0 r.markArchValue
  have he : r.archCost s = ∑ b, f b := by
    rw [archCost,← F.mark_total r.markArchValue,Fintype.sum_prod_type]
  rw [he,← r.lifts.sum f,totalOn]
  exact sum_congr rfl fun g _ => sum_congr rfl fun I _ => r.marked_piece F hq hs g I

#print axioms marked_total
end ErdosWoods.Comparison.Orders.Radicals
